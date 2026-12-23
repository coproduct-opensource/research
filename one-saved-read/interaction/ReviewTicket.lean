import ReviewImage
import ReviewControl

/-! The same hidden input and the same issued handle become a
    two-view record. A ticket can answer arbitrary later questions
    about slots. Its guest bits are the least possible disclosures. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

variable {n : Nat} {A : Site}

def questions (n : Nat) := Formats.visible (Finite.slots n)

def relation (A : Site) (p : A.owner.val → Fin n → Bool) : Mask (Views.pair A (questions n)) where
  owner x := p x.1 x.2
  guest z := may A (fun a => p a z.2) z.1
  down x e := may_iff.mpr ⟨x.1,rfl,e⟩

def issueTest (A : Site) (p : A.owner.val → Fin n → Bool) :
    Move A (tickets (questions n)) := Views.issue (relation A p)

theorem contact (p : A.owner.val → Fin n → Bool) (x : A.owner.val)
    (z : A.guest.val) (i : Fin n) :
    ((issueTest A p).owner x).val.1 i = p x i ∧
    (issueTest A p).guest z i = may A (fun a => p a i) z := ⟨rfl,rfl⟩

theorem least_ticket {f : Move A (tickets (questions n))} {p : A.owner.val → Fin n → Bool}
    (h : ∀ a i, p a i = true → (f.owner a).val.1 i = true)
    (z : A.guest.val) (i : Fin n) (e : (issueTest A p).guest z i = true) :
    f.guest z i = true := by
  obtain ⟨x,rfl,t⟩ := (may_iff (A:=A) (P:=fun a => p a i) (z:=z)).mp e
  rw [← f.preserves x]
  exact (consistent_iff _ _).mp (f.owner x).property i (h x i t)

def file (s : Plan n) : Site where
  owner := Finite.both (Finite.slots n) Finite.bit
  guest := Finite.slots n
  report w := handle s w.1

def failed (a : Batch n) (w : Input n) (i : Fin n) := !(cell a w i)

def demand (a : Batch n) (s : Plan n) := issueTest (file s) (failed a)

theorem failed_iff (a : Batch n) (w : Input n) (i : Fin n) :
    failed a w i = true ↔ w.1 = i ∧ w.2 = false := by
  rcases w with ⟨p,b⟩
  cases b <;> simp [failed,bit_law,bit]

theorem audience (a : Batch n) (s : Plan n) (z i : Fin n) :
    (demand a s).guest z i = true ↔ handle s i = z := by
  change may (file s) (fun w => failed a w i) z = true ↔ _
  refine (may_iff (A:=file s) (P:=fun w => failed a w i) (z:=z)).trans ?_
  constructor
  · rintro ⟨x,e,h⟩
    exact (congrArg (handle s) ((failed_iff _ _ _).mp h).1).symm.trans e
  · intro e
    exact ⟨(i,false),e,(failed_iff _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem public_schedule (a : Batch n) {s : Plan n} (f : Form s) (p i : Fin n) :
    (demand a s).guest (handle s p) i = true ↔ i ∈ s p := by
  rw [audience,eq_comm,handle_eq f]
  exact (f.exactClass p i).symm

theorem unavoidable {a : Batch n} {d : Desk n} {s : Plan n} (k : Correct a d)
    (f : Form s) (e : ∀ p q, s p = s q ↔ d.give p = d.give q)
    {p : Fin n} {xs : Tape n} {b : Bool} (r : d.run (p,true) xs b) :
    ∀ i, (demand a s).guest (handle s p) i = true → i ∈ xs :=
  fun i v => needed k r ((e p i).mp ((f.exactClass _ _).mp ((public_schedule a f p i).mp v)))

theorem unchanged (a : Batch n) (s : Plan n) (z i : Fin n) :
    (demand a s).guest z i = (demand (plain n) s).guest z i :=
  Bool.eq_iff_iff.mpr ((audience a s z i).trans (audience _ _ _ _).symm)

end Catena.Audit.Geometry
