// SPDX-License-Identifier: MIT OR Apache-2.0
//! CR1. The reader supplies the job and expected checkpoint separately.
use super::audit::{Job, Review};
use super::block::Execution;

fn nat(v: &mut Vec<u8>, n: usize) {
    v.extend(std::iter::repeat_n(255, n / 255));
    v.push((n % 255) as u8);
}

fn words(v: &mut Vec<u8>, xs: &[u32]) {
    for w in xs {
        v.extend(w.to_le_bytes());
    }
}

fn bill(v: &mut Vec<u8>, fixed: usize, k: usize) {
    nat(v, fixed + 22 * k);
    nat(v, fixed + 6 * k);
}

#[derive(Clone, Copy)]
enum Point {
    Start,
    Issued,
    Reads(usize),
    Held(usize),
    Returned,
}

struct Writer<'a> {
    binding: Vec<u8>,
    review: &'a Review,
    run: &'a Execution,
}

impl Writer<'_> {
    fn packet(&self, out: &mut Vec<u8>, point: Point) {
        use Point::*;
        let mut v = self.binding.clone();
        let r = self.review;
        let x = self.run;
        let (tag, num, access) = match point {
            Start => (0u8, 0, 0),
            Issued => (1, 0, 0),
            Reads(n) => (2, n, 0),
            Held(n) => (3, r.paid.len(), n),
            Returned => (3, r.paid.len(), x.events.len()),
        };
        v.push(tag);
        if tag > 0 {
            nat(&mut v, r.key.into());
        }
        if tag > 1 {
            nat(&mut v, num);
            for &(i, ok) in &r.paid[..num] {
                nat(&mut v, i.into());
                v.push(ok.into());
            }
        }
        let mut post = &x.cuts[access];
        if tag == 3 {
            v.push(r.yes.into());
            bill(&mut v, 3, num);
            v.push(r.route);
            nat(&mut v, access);
            for e in &x.events[..access] {
                v.push(e.write.into());
                nat(&mut v, e.slot);
                v.extend(e.value.to_le_bytes());
            }
            if matches!(point, Returned) {
                v.push(1);
                v.extend(x.reply.to_le_bytes());
                post = &x.final_state;
            } else {
                v.push(0);
            }
        }
        nat(&mut v, post.len());
        words(&mut v, post);
        bill(&mut v, tag.into(), num);
        nat(&mut v, usize::from(access > 0));
        if access > 0 && post[7] != 0 {
            v.push(1);
            words(&mut v, &post[12..15]);
            v.push(post[7].try_into().unwrap());
        } else {
            v.push(0);
        }
        assert!(v.len() <= 4096);
        out.extend((v.len() as u32).to_le_bytes());
        out.extend(v);
    }
}

pub fn append(
    out: &mut Vec<u8>,
    serial: usize,
    job: Job,
    program: &[u8],
    image: &[u8],
    review: &Review,
    run: &Execution,
) -> usize {
    let mut binding = vec![67, 82, 1];
    nat(&mut binding, serial);
    for bytes in [program, image] {
        nat(&mut binding, bytes.len());
        binding.extend(bytes);
    }
    words(&mut binding, &job.request);
    nat(&mut binding, job.initial.len());
    words(&mut binding, &job.initial);
    let w = Writer {
        binding,
        review,
        run,
    };
    w.packet(out, Point::Start);
    w.packet(out, Point::Issued);
    for i in 0..=review.paid.len() {
        w.packet(out, Point::Reads(i));
    }
    for i in 0..=run.events.len() {
        w.packet(out, Point::Held(i));
    }
    w.packet(out, Point::Returned);
    5 + review.paid.len() + run.events.len()
}
