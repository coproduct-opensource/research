// SPDX-License-Identifier: MIT OR Apache-2.0
//! Two distinct kinds of calls. Normal returns and retries execute the
//! original leaf. Stops use fixed test copies with exactly two words at
//! the continuation replaced. No input bytes are executable.
use super::audit::{Block, Request};
use super::block::{Event, Executor};

core::arch::global_asm!(include_str!("../../store/src/commit.s"));
core::arch::global_asm!(include_str!(concat!(env!("OUT_DIR"), "/stops.s")));
type Leaf = unsafe extern "C" fn(*mut u32, u32, u32, u32, u32) -> u32;
include!(concat!(env!("OUT_DIR"), "/entries.rs"));

unsafe extern "C" {
    static catena_commit_image: [u8; 236];
    fn catena_commit(ptr: *mut u32, g: u32, i: u32, v: u32, r: u32) -> u32;
}

pub struct Native(());

impl Native {
    fn bind(image: &[u8]) -> Option<Self> {
        // SAFETY: commit.s and build.rs supply readable, immutable
        // Mach-O text with exactly 59 instructions per symbol.
        let linked = unsafe { &catena_commit_image };
        if linked.as_ptr() != catena_commit as *const u8 || linked != image {
            return None;
        }
        for &(pc, entry, symbol) in STOPS {
            let mut expected = *linked;
            let offset = (pc + 1) * 4;
            let save = if matches!(pc, 37 | 41) {
                0x2a0503e0u32
            } else {
                0x2a1f03e0
            };
            expected[offset..offset + 4].copy_from_slice(&save.to_le_bytes());
            expected[offset + 4..offset + 8].copy_from_slice(&0xd65f03c0u32.to_le_bytes());
            // SAFETY: each generated static names its own 236-byte
            // immutable linked image. Check the entry alias as well.
            if symbol.cast::<u8>() != entry as *const u8 || unsafe { *symbol } != expected {
                return None;
            }
        }
        Some(Self(()))
    }

    pub fn verify(image: &[u8]) -> Self {
        let native = Self::bind(image).expect("wrong linked image, stop variant or entry");
        let mut changed = image.to_vec();
        for i in 0..image.len() {
            changed[i] ^= 1;
            assert!(Self::bind(&changed).is_none());
            changed[i] ^= 1;
        }
        assert!(Self::bind(&image[..235]).is_none());
        changed.push(0);
        assert!(Self::bind(&changed).is_none());
        println!(
            "PASS linked normal return and stops {:?}, 238 invalid bindings refused",
            STOPS.iter().map(|s| s.0).collect::<Vec<_>>()
        );
        native
    }
}

impl Executor for Native {
    fn call(&self, m: &mut Block, [g, i, v]: Request, r: u8, stop: Option<&Event>) -> u32 {
        let run: Leaf = match stop {
            None => catena_commit,
            Some(e) => STOPS.iter().find(|s| s.0 == e.pc).expect("missing stop").1,
        };
        // SAFETY: all fixed entries use only offsets 0..56 of one
        // exclusive aligned block and caller-saved registers. The
        // only added instructions copy a scalar and return. No escape.
        unsafe { run(m.as_mut_ptr(), g, i, v, r.into()) }
    }
}
