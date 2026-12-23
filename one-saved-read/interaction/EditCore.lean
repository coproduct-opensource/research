import EditImage

/-! A small sequential machine projects the 32-bit registers, equality, the unsigned lower flag and all payload accesses. X0 addresses the exclusive block until W0 is written. Thereafter no memory instruction is admitted. Each access uses the memory after all preceding writes. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record.Arm

open Tape

structure Core where
  regs : Nat → Word
  equal : Bool
  lower : Bool
  based : Bool
  events : List Access

def initial (p : Request) (raw : Word) (scratch : Core) : Core where
  regs
    | 1 => p.generation
    | 2 => p.index
    | 3 => p.value
    | 4 => raw
    | r => scratch.regs r
  equal := scratch.equal
  lower := scratch.lower
  based := true
  events := []

def get (s : Core) (reg : Nat) : Word := if reg = 31 then 0 else s.regs reg

def update (s : Core) (t : Nat) (val : Word) : Core :=
  {s with based := s.based && decide (t ≠ 0), regs := fun i => if i = t then val else s.regs i}

def compare (s : Core) (x y : Word) : Core :=
  {s with equal := decide (x = y),lower := decide (x.toNat < y.toNat)}

def store (s : Core) (reg slot : Nat) : Core :=
  {s with events := s.events ++ [.write slot (get s reg)]}

def load (m : Memory) (s : Core) (reg slot : Nat) : Core :=
  let w := applyAll m s.events slot
  {update s reg w with events := s.events ++ (if slot < 8 then [] else [.read slot w])}

def done (s : Core) : Output := ⟨get s 0,s.events⟩

/-- Offsets are in words and start at the branch. Inputs to the interpreter are decoded
instructions. The storage model admits only transfers to the fifteen allocated slots. -/
def step {α : Type} (m : Memory) (s : Core) (next : List Op → Core → α)
    (leave : Core → α) (invalid : α) : List Op → α
  | [] => invalid
  | op::rest =>
    let jump := fun i => next (rest.drop (i-1)) s
    match op with
    | .ret => leave s
    | .ldr t i => if s.based && decide (i < 15) then next rest (load m s t i) else invalid
    | .str t i => if s.based && decide (i < 15) then next rest (store s t i) else invalid
    | .cmp x y => next rest (compare s (get s x) (get s y))
    | .imm x k => next rest (compare s (get s x) (UInt32.ofNat k))
    | .ne i => if s.equal then next rest s else jump i
    | .eq i => if s.equal then jump i else next rest s
    | .hs i => if s.lower then next rest s else jump i
    | .b i => jump i
    | .mov r => next rest (update s 0 (get s r))

def run (m : Memory) : Nat → List Op → Core → Option Output
  | 0,_,_ => none
  | fuel+1,ops,s => step m s (run m fuel) (some ∘ done) none ops

def sample (m : Memory) : Nat → List Op → Core → Option (List Access)
  | 0,_,s => some s.events
  | fuel+1,ops,s => step m s (sample m fuel) (some ∘ Core.events) none ops

def execute (bs : Bytes) (m : Memory) (p : Request) (raw : Word) (scratch : Core) := do
  let code ← fetch 59 bs
  run m 59 code (initial p raw scratch)

end Catena.Interaction.Storage.Record.Arm
