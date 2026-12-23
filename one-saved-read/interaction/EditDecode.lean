import EditDisclosure
import ColumnCanonical

/-! Admit only the A64 encodings used by this routine. All direct branches run forward. They are relative to the branch instruction itself. Static memory references are unsigned scaled 32-bit transfers through X0. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record.Arm

open Tape
open Relay.Guard (le32 read_le)

inductive Op where
  | ldr (reg slot : Nat)
  | str (reg slot : Nat)
  | cmp (x y : Nat)
  | imm (x k : Nat)
  | eq (offset : Nat)
  | ne (offset : Nat)
  | hs (offset : Nat)
  | b (offset : Nat)
  | mov (reg : Nat)
  | ret
  deriving DecidableEq

def Op.number : Op → Nat
  | .ldr t i => 0xb9400000 + i*1024 + t
  | .str t i => 0xb9000000 + i*1024 + t
  | .cmp x y => 0x6b00001f + y*65536 + x*32
  | .imm x k => 0x7100001f + k*1024 + x*32
  | .eq o => 0x54000000 + o*32
  | .ne o => 0x54000001 + o*32
  | .hs o => 0x54000002 + o*32
  | .b o => 0x14000000 + o
  | .mov r => 0x2a0003e0 + r*65536
  | .ret => 0xd65f03c0

/-- The routine never alters the base until its final return pair. -/
def candidates (w : Nat) : List Op :=
  let t := w % 32
  let x := w / 32 % 32
  let y := w / 65536 % 32
  let k := w / 1024 % 4096
  let o := w / 32 % 262144
  let p := w % 33554432
  [.mov y,.ret] ++
    (if k < 15 ∧ t ≠ 0 ∧ t ≠ 31 then [.ldr t k,.str t k] else []) ++
    (if x ≠ 31 then [.cmp x y,.imm x k] else []) ++
    (if o = 0 then [] else [.eq o,.ne o,.hs o]) ++
    (if p = 0 then [] else [.b p])

def decode (w : Word) : Option Op :=
  (candidates w.toNat).find? fun op => decide (op.number = w.toNat)

def bytecode (ops : List Op) : Bytes :=
  ops.foldr (fun op tail => le32.push (UInt32.ofNat op.number) tail) []

def fetch : Nat → Bytes → Option (List Op)
  | 0,bs => if bs.isEmpty then some [] else none
  | n+1,bs => do
    let (w,rest) ← le32.read bs
    let first ← decode w
    let tail ← fetch n rest
    return first::tail

variable {w : Word} {op : Op} {bs : Bytes} {n : Nat} {ops : List Op}

theorem decoded (h : decode w = some op) : UInt32.ofNat op.number = w := by
  have e := List.find?_some h
  rw [of_decide_eq_true e,UInt32.ofNat_toNat]

theorem complete (h : fetch n bs = some ops) : bs = bytecode ops ∧ ops.length = n := by
  induction n generalizing bs ops with
  | zero =>
    cases bs with
    | nil =>
      rw [fetch] at h
      have e : [] = ops := Option.some_inj.mp h
      subst ops
      exact ⟨rfl,rfl⟩
    | cons => simp [fetch] at h
  | succ n ih =>
    rw [fetch] at h
    obtain ⟨⟨v, tail⟩, read, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, operation, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, next, h⟩ := Option.bind_eq_some_iff.mp h
    have e : i :: rest = ops := Option.some_inj.mp h
    subst ops
    obtain ⟨eq,len⟩ := ih next
    refine ⟨?_,congrArg Nat.succ len⟩
    change bs = le32.push (UInt32.ofNat i.number) (bytecode rest)
    rw [decoded operation,← eq]
    exact read_le.mp read

end Catena.Interaction.Storage.Record.Arm
