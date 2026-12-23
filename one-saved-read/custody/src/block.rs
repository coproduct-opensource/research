// SPDX-License-Identifier: MIT OR Apache-2.0
//! The logical edit and the cuts at which to compare an execution.
use super::audit::{Block, COPY, Decision, Job, Request, SHARE, offered};

#[derive(Clone, Copy, Debug)]
pub struct Event {
    pub pc: usize,
    pub write: bool,
    pub slot: usize,
    pub value: u32,
}

fn put(pc: usize, slot: usize, value: u32) -> Event {
    Event {
        pc,
        write: true,
        slot,
        value,
    }
}

fn plan(b: &Block, req: Request, route: u8) -> Vec<Event> {
    let mask = offered(b, req);
    let copy = match route {
        1 if mask & SHARE != 0 => false,
        2 if mask & COPY != 0 => true,
        _ => return vec![],
    };
    let [generation, index, word] = req;
    let code = u32::from(route);
    let mut out = vec![
        put(31, 6, code),
        put(32, 12, generation),
        put(33, 13, index),
        put(34, 14, word),
    ];
    let ix = index as usize;
    if copy {
        for i in 0..b[3] as usize {
            let pc = 37 + 4 * i;
            let value = b[8 + i];
            out.push(Event {
                pc,
                write: false,
                slot: 8 + i,
                value,
            });
            out.push(put(pc + 1, 10 + i, value));
        }
        out.push(put(45 + 2 * ix, 10 + ix, word));
    } else {
        out.push(put(51 + 2 * ix, 8 + ix, word));
    }
    out.push(put(54, 7, code));
    out
}

pub trait Executor {
    fn call(&self, m: &mut Block, req: Request, route: u8, stop: Option<&Event>) -> u32;
}

pub struct Model;

impl Executor for Model {
    fn call(&self, m: &mut Block, req: Request, route: u8, stop: Option<&Event>) -> u32 {
        let events = plan(m, req, route);
        for e in &events {
            if e.write {
                m[e.slot] = e.value;
            }
            if stop.is_some_and(|s| s.pc == e.pc) {
                return if e.write { 0 } else { m[e.slot] };
            }
        }
        assert!(stop.is_none(), "unreachable cut");
        if events.is_empty() { 0 } else { route.into() }
    }
}

/// Separate fresh invocations let us test interrupted states without
/// modifying the normal execution. The owner keeps both grant words.
pub struct Execution {
    pub events: Vec<Event>,
    pub cuts: Vec<Block>,
    pub final_state: Block,
    pub reply: u32,
}

fn project(original: Block, mut held: Block) -> Block {
    held[4..6].copy_from_slice(&original[4..6]);
    held
}

pub fn exercise(x: &impl Executor, job: Job, d: &Decision, proposal: u8) -> Option<Execution> {
    let r = d.result.route;
    if r != proposal {
        return None;
    }
    let req = job.request;
    let mut expected = d.loan;
    let mut events = vec![];
    let mut cuts = vec![job.initial];
    for e in plan(&d.loan, req, r) {
        if e.write {
            expected[e.slot] = e.value;
        }
        let mut stopped = d.loan;
        let read = x.call(&mut stopped, req, r, Some(&e));
        assert_eq!(
            stopped, expected,
            "cut after instruction {} in {job:?}",
            e.pc
        );
        assert_eq!(
            read,
            if e.write { 0 } else { e.value },
            "stop result {}",
            e.pc
        );
        events.push(Event {
            value: if e.write { stopped[e.slot] } else { read },
            ..e
        });
        let post = project(job.initial, stopped);
        cuts.push(post);
        assert_ne!(post[6], 0);
        let mut retry = post;
        assert_eq!(x.call(&mut retry, req, r, None), 0, "retry accepted");
        assert_eq!(retry, post, "retry changed memory");
    }
    let mut full = d.loan;
    let reply = x.call(&mut full, req, r, None);
    assert_eq!(reply, u32::from(r), "selector refused for {job:?}");
    assert_eq!(full, expected, "normal return in {job:?}");
    Some(Execution {
        events,
        cuts,
        final_state: project(job.initial, full),
        reply,
    })
}
