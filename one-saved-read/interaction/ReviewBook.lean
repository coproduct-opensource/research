import ReviewMachine

/-! A single finite table answers every demand and veto request.
    Public history is a set of successful slots. Installation selects
    one arrow, with no choice over future histories. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats

variable {n : Nat}

def controls (n : Nat) :=
  visible (Finite.both Finite.bit (Finite.policies (Finite.slots n)))

abbrev Control (n : Nat) := Bool × (Fin n → Bool)

def publicInput (s : Plan n) := Views.pair (file s) (controls n)

def seen (xs : Tape n) (i : Fin n) := present i xs

theorem live_eq (w : Input n) (xs : Tape n) :
    live w xs = (w.2 || !(seen xs w.1)) := by
  induction xs with
  | nil => simp [live,seen,present]
  | cons i xs ih =>
    change (bit w i && live w xs) = _
    rw [ih]
    have k : seen (i :: xs) w.1 = (decide (i = w.1) || seen xs w.1) := rfl
    rw [k]
    by_cases e : i = w.1
    · subst i; cases b : w.2 <;> simp [bit,b]
    · simp [bit,e,Ne.symm e]

def replies (a : Batch n) (c : Terms n) (s : Plan n) (k : Control n) :
    Move (file s) (tickets (questions n)) :=
  if k.1 then demand a s else
    issueTest (file s) (fun w i => (w.2 || !(k.2 w.1)) && !(c.grant w i))

def book (a : Batch n) (c : Terms n) (s : Plan n) :
    Move (publicInput s) (tickets (questions n)) where
  owner x := (replies a c s x.2).owner x.1
  guest z := (replies a c s z.2).guest z.1
  preserves x := (replies a c s x.2).preserves _

def start (n : Nat) : Control n := (true,fun _ => false)
def continueAt (xs : Tape n) : Control n := (false,seen xs)

theorem request (a : Batch n) (c : Terms n) (s : Plan n) (z : Fin n) (xs : Tape n) :
    (book a c s).guest (z,start n) = (demand a s).guest z ∧
    (book a c s).guest (z,continueAt xs) = (forbid c s xs).guest z := by
  have e : veto c xs = (fun w i => (w.2 || !(seen xs w.1)) && !(c.grant w i)) := by
    exact funext fun w => funext fun i => by rw [veto,live_eq]
  refine ⟨rfl,?_⟩
  unfold forbid
  erw [e]
  rfl

def lower {s : Plan n} (f : Move (publicInput s) (tickets (questions n))) (z : Fin n) :=
  guard (fun i => f.guest (z,start n) i)
    (fun xs i => f.guest (z,continueAt xs) i) [] (s z)

theorem generated (a : Batch n) (c : Terms n) (s : Plan n) (z : Fin n) :
    lower (book a c s) z = machine a c s z := by
  have e :
      (fun (xs : Tape n) (i : Fin n) => (book a c s).guest (z,continueAt xs) i) =
      (fun xs i => (forbid c s xs).guest z i) :=
    funext fun xs => (request a c s z xs).2
  unfold lower machine
  erw [e]
  rfl

universe u v
variable {C : Frame.{u,v}} {K : Kit} {m k b : Nat} {seed : Batch m}

/-- Exact installation is at the program semantics boundary.
    Turning an abstract arrow into host instructions is a separate
    obligation. The table itself runs directly. -/
def Instantiated (P : Presenter C K) (a : Batch n) (c : Terms n) (s : Plan n) :=
  ∃ X Y, ∃ i : Iso (C:=model) (P.form X).val (publicInput s),
    ∃ j : Iso (C:=model) (P.form Y).val (tickets (questions n)),
    ∃ p : C.Term X Y, read P i j p = book a c s ∧
      (∀ q, read P i j q = book a c s → q = p) ∧
      ∀ z, lower (read P i j p) z = machine a c s z

theorem installed (P : Presenter C K) (g : b < m) (h : Service K seed k b)
    (a : Batch n) (c : Terms n) (s : Plan n) : Instantiated P a c s := by
  obtain ⟨X,Y,i,j,u⟩ := ((installs_everywhere P g seed k).mp h).1
    (publicInput s) (tickets (questions n))
  obtain ⟨p,l,r⟩ := u (book a c s)
  exact ⟨X,Y,i,j,p,l,r,fun z => (congrArg (fun a => lower a z) l).trans (generated _ _ _ _)⟩

end Catena.Audit.Geometry
