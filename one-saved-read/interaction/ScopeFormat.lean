import ScopeFields

/-! Invertible fields for all paid logs, accesses and moments. The
    type parameter fixes the interface size before any row is read. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

def readPosition (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i,h⟩ else Option.none

def position (n : Nat) : Codec (Fin n) :=
  subset variableNat (readPosition n) Fin.val fun i => by
    rw [readPosition,dite_eq_left i.isLt]

def denomination : Codec Audit.Bill :=
  convert (Tape.pair variableNat variableNat) (fun z => ⟨z.1,z.2⟩)
    (fun b => (b.work,b.time)) fun _ => rfl

def way : Codec Route :=
  subset octet (fun k => if k = 0 then some .refuse else if k = 1 then some .share
    else if k = 2 then some .copy else Option.none) opcode fun q => by cases q <;> rfl

def requestFields : Codec Request :=
  convert (Tape.pair le32 (Tape.pair le32 le32)) (fun p => ⟨p.1,p.2.1,p.2.2⟩)
    (fun q => (q.generation,q.index,q.value)) fun _ => rfl

def touch : Codec Access :=
  convert (Tape.pair flag (Tape.pair variableNat le32))
    (fun x => if x.1 then .write x.2.1 x.2.2 else .read x.2.1 x.2.2)
    (fun e => match e with
      | .read i v => (false,i,v)
      | .write i v => (true,i,v))
    fun e => by cases e <;> rfl

def logs (n : Nat) := chunk (Tape.pair (position n) flag)

def transcript (n : Nat) : Codec (Trace n) :=
  convert (Tape.pair (position n) (Tape.pair (logs n)
    (Tape.pair flag (Tape.pair denomination way))))
    (fun b => ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2⟩)
    (fun x => (x.handle,x.probes,x.answer,x.bill,x.route))
    fun _ => rfl

def editRecord (n : Nat) := Tape.pair (transcript n) (Tape.pair (chunk touch) (optional le32))

def progress (n : Nat) : Codec (Moment n) where
  push
    | .start,bs => 0 :: bs
    | .issued i,bs => 1 :: (position n).push i bs
    | .reads i ys,bs => 2 :: (Tape.pair (position n) (logs n)).push (i,ys) bs
    | .custody x xs v,bs => 3 :: (editRecord n).push (x,xs,v) bs
  read
    | 0 :: bs => some (.start,bs)
    | 1 :: bs => ((position n).read bs).map fun p => (.issued p.1,p.2)
    | 2 :: bs => ((Tape.pair (position n) (logs n)).read bs).map fun p =>
        (.reads p.1.1 p.1.2,p.2)
    | 3 :: bs => ((editRecord n).read bs).map fun p => (.custody p.1.1 p.1.2.1 p.1.2.2,p.2)
    | _ => Option.none
  round x bs := by cases x <;> simp [Codec.round]

end Catena.Custody
