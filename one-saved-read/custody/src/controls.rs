// SPDX-License-Identifier: MIT OR Apache-2.0
use super::audit::{BOTH, Block, Job, OPEN, Order, Request, review};
use super::block::{Event, Executor, exercise};

struct Never;
impl Executor for Never {
    fn call(&self, _: &mut Block, _: Request, _: u8, _: Option<&Event>) -> u32 {
        panic!("unexpected dispatch")
    }
}

pub fn check(x: &impl Executor) {
    let current = Job::new(Order::First, 0, true, BOTH, BOTH, 0, (2, 0));
    let program = current.approved();
    let mut bad = program.clone();
    for i in 0..bad.len() {
        bad[i] ^= 1;
        assert!(current.decide(&bad, 0, OPEN).is_none());
        bad[i] ^= 1;
    }
    let mut revoked = OPEN;
    revoked[1][0] = false;
    assert!(current.decide(&program, 0, revoked).is_none());
    let d = current.decide(&program, 0, OPEN).unwrap();
    assert_eq!((d.result.route, d.result.paid.len()), (1, 2));
    assert!(exercise(&Never, current, &d, 2).is_none());
    assert_eq!(d.result.paid, [(0, true), (1, true)]);
    let mut withdrawn = current;
    withdrawn.restrict = 0;
    let w = withdrawn.decide(&program, 0, OPEN).unwrap();
    assert_eq!(w.result.route, 0);
    assert_eq!(w.result.paid, d.result.paid);
    let mut held = w.loan;
    assert_eq!(x.call(&mut held, current.request, 1, None), 0);
    assert_eq!(held, w.loan);
    for (action, route) in [(1, 0), (2, 2)] {
        let job = Job::new(Order::First, 0, true, BOTH, BOTH, action, (2, 0));
        let result = job.decide(&program, 0, OPEN).unwrap();
        assert_eq!(result.result.route, route);
        let mut block = result.loan;
        assert_eq!(x.call(&mut block, job.request, 1, None), 0);
        assert_eq!(block, result.loan);
    }
    let indexed = Job::new(Order::Index, 0, false, BOTH, BOTH, 0, (1, 0));
    let bytes = indexed.approved();
    assert!(!indexed.decide(&bytes, 0, OPEN).unwrap().result.yes);
    assert!(review(&bytes, 1, |i| indexed.cell(i)).unwrap().yes);
    assert!(indexed.decide(&bytes, 1, OPEN).is_none());
    println!(
        "PASS program, read, selector, live limit, group withdrawal, independent copy and misissued handle controls"
    );
}
