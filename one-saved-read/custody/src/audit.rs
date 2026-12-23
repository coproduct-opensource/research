// SPDX-License-Identifier: MIT OR Apache-2.0
//! Independent evaluation of the two installations on the published grid.
pub type Block = [u32; 15];
pub type Request = [u32; 3];
pub const SHARE: u8 = 2;
pub const COPY: u8 = 1;
pub const BOTH: u8 = SHARE | COPY;
pub const SLOTS: usize = 2;
pub const OPEN: [[bool; SLOTS]; SLOTS] = [[true; SLOTS]; SLOTS];
pub type Permissions = [[bool; SLOTS]; SLOTS];

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Order {
    First,
    Second,
    Index,
}

impl Order {
    fn rows(self) -> [Vec<u8>; SLOTS] {
        match self {
            Self::First => [vec![0, 1], vec![0, 1]],
            Self::Second => [vec![1, 0], vec![1, 0]],
            Self::Index => [vec![0], vec![1]],
        }
    }
    fn issue(self, slot: u8) -> u8 {
        match self {
            Self::First => 0,
            Self::Second => 1,
            Self::Index => slot,
        }
    }
}

// The actions are Ada at time 2, withdrawn at 3 and withdrawn with a standing grant at 3.
#[derive(Copy, Clone)]
struct Row {
    home: bool,
    still_writer: bool,
    exception: bool,
    tick: u8,
}

impl Row {
    fn calibration(local: bool) -> Self {
        Self {
            home: local,
            still_writer: true,
            exception: false,
            tick: 3,
        }
    }
    fn fresh(self) -> bool {
        self.tick < 3 || self.still_writer
    }
    fn reference(self) -> [bool; 4] {
        let common = self.home && self.fresh();
        [common, common, common, self.exception]
    }
    fn paths(self, right: bool) -> [bool; 4] {
        // Both settings refresh the cluster, application and proxy at use.
        // All approvals are current and positive on this grid.
        let old_cloud = self.tick < 5 || self.still_writer;
        let group = self.fresh();
        let role = group;
        let repeated_role = right || role;
        let check_home = !right || self.home;
        [
            self.home && old_cloud && group,
            self.home && role,
            role && repeated_role && check_home,
            self.exception,
        ]
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Job {
    pub order: Order,
    pub hidden: u8,
    pub right: bool,
    guard: u8,
    action: u8,
    pub restrict: u8,
    pub initial: Block,
    pub request: Request,
}

impl Job {
    pub fn new(
        order: Order,
        hidden: u8,
        right: bool,
        guard: u8,
        owner: u8,
        action: u8,
        shape: (u32, u32),
    ) -> Self {
        let sh = u32::from(owner & SHARE != 0);
        let cp = u32::from(owner & COPY != 0);
        Self {
            order,
            hidden,
            right,
            guard,
            action,
            restrict: BOTH,
            initial: [9, 1, 1, shape.0, sh, cp, 0, 0, 11, 12, 21, 22, 0, 0, 0],
            request: [9, shape.1, 73],
        }
    }
    pub fn issued(self) -> u8 {
        self.order.issue(self.hidden)
    }
    fn gates(self) -> u8 {
        let row = Row {
            home: true,
            still_writer: false,
            exception: self.action == 2,
            tick: if self.action == 0 { 2 } else { 3 },
        };
        let [cluster, application, header, standing] = row.paths(self.right);
        let share = if cluster { SHARE } else { 0 };
        let copy = if application || header || standing {
            COPY
        } else {
            0
        };
        (share | copy) & self.restrict
    }
    pub fn cell(&self, i: u8) -> bool {
        let row = Row::calibration(i != self.hidden);
        row.paths(self.right) == row.reference()
    }
    pub fn approved(&self) -> Vec<u8> {
        let rights = [BOTH, self.guard, BOTH]
            .into_iter()
            .fold(BOTH, |a, b| a & b);
        let mut out = vec![67, 65, 1, 2];
        for mask in 0..4 {
            out.push(match mask & rights {
                0 => 0,
                COPY => 2,
                _ => 1,
            });
        }
        for row in self.order.rows() {
            out.push(row.len() as u8);
            out.extend(row);
        }
        out
    }
    pub fn decide(&self, program: &[u8], key: u8, permit: Permissions) -> Option<Decision> {
        // Both installations must be admissible for each hidden slot.
        // The right installation takes the entire row.
        let allowed = self
            .order
            .rows()
            .iter()
            .zip(permit)
            .all(|(row, p)| row.iter().all(|i| p[*i as usize]));
        if !allowed || self.approved() != program || key != self.issued() {
            return None;
        }
        let mut result = review(program, key, |i| self.cell(i))?;
        let mut loan = self.initial;
        // The review has already ended. No route bit, result or hidden
        // setting was available to the paid walk.
        let residual = if result.yes {
            self.gates() & self.guard
        } else {
            0
        };
        if residual & SHARE == 0 {
            loan[4] = 0;
        }
        if residual & COPY == 0 {
            loan[5] = 0;
        }
        let live = offered(&self.initial, self.request) & self.gates();
        result.route = if result.yes {
            program[4 + usize::from(live)]
        } else {
            0
        };
        Some(Decision { result, loan })
    }
}

pub fn offered(b: &Block, [generation, index, _]: Request) -> u8 {
    if b[0] != generation
        || b[1] != 1
        || b[2] != 1
        || b[3] > 2
        || index >= b[3]
        || b[6] != 0
        || b[7] != 0
    {
        return 0;
    }
    (SHARE * u8::from(b[4] == 1)) | (COPY * u8::from(b[5] == 1))
}

#[derive(Debug, Clone)]
pub struct Review {
    pub key: u8,
    pub paid: Vec<(u8, bool)>,
    pub yes: bool,
    pub route: u8,
}
pub struct Decision {
    pub result: Review,
    pub loan: Block,
}

pub fn review(program: &[u8], key: u8, mut query: impl FnMut(u8) -> bool) -> Option<Review> {
    let mut rows = program.get(8..)?;
    let mut paid = vec![];
    for id in 0..=key {
        let (&len, tail) = rows.split_first()?;
        let (row, rest) = tail.split_at_checked(usize::from(len))?;
        if id == key {
            for &i in row {
                let yes = query(i);
                paid.push((i, yes));
                if !yes {
                    break;
                }
            }
        }
        rows = rest;
    }
    let yes = paid.last()?.1;
    Some(Review {
        key,
        paid,
        yes,
        route: 0,
    })
}

pub fn grid() -> Vec<Job> {
    let mut jobs = vec![];
    for script in [Order::First, Order::Second, Order::Index] {
        for position in 0..2 {
            for right in [false, true] {
                for guard in 0..4 {
                    for owner in 0..4 {
                        for action in 0..3 {
                            for shape in [(1, 0), (2, 0), (2, 1)] {
                                jobs.push(Job::new(
                                    script, position, right, guard, owner, action, shape,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    jobs
}
