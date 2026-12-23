import MarkFind

/-! Two finite clients test one observation level. The first records
three alternatives wherever p can be seen. The second has one request
at p and each coarser context. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink

variable {P : Levels} {p i j k : Level P}

def labelsAt (p q : Level P) := filter ternary fun (c : Ink) => decide (P.sees p q ∨ c = blank)

def branch (p q : Level P) (c : Ink) : (labelsAt p q).val :=
  if h : P.sees p q then ⟨c,decide_eq_true (.inl h)⟩
  else ⟨blank,decide_eq_true (.inr rfl)⟩

theorem branch_here (p : Level P) (c : Ink) : (branch p p c).val = c := by
  simp [branch,P.self] <;> rfl

theorem branch_label (p q : Level P) (x : (labelsAt p q).val) :
    branch p q x.val = x := by
  have v : P.sees p q ∨ (show Ink from x.val) = blank := of_decide_eq_true x.property
  apply Subtype.ext
  by_cases h : P.sees p q
  · simp [branch,h]
  · simp [branch,h,v.resolve_left h] <;> rfl

theorem branch_cut (p : Level P) (h : P.sees i j) (c : Ink) :
    branch p i (branch p j c).val = branch p i c := by
  by_cases t : P.sees p i
  · simp [branch,t,P.chain t h] <;> rfl
  · simp [branch,t] <;> rfl

def branches (p : Level P) : Diagram P where
  cells := labelsAt p
  cut := fun {a _} _ x => branch p a x.val
  stay q x := branch_label p q x
  iter := fun h _ x => branch_cut p h x.val

def request (p : Level P) : Diagram P where
  cells q := filter done fun _ => decide (P.sees q p)
  cut h x := ⟨(),decide_eq_true (P.chain h (of_decide_eq_true x.property))⟩
  stay := by intro q x; apply Subtype.ext; rfl
  iter := by intros; rfl

def asked (p : Level P) : Row (request p) p := ⟨(),decide_eq_true (P.self p)⟩

variable {B : Diagram P}

def deliver (x : Row B p) : Map (request p) B where
  read _ j := B.cut (of_decide_eq_true j.property) x
  agree _ _ := B.iter _ _ _

theorem delivered (x : Row B p) : (deliver x).read p (asked p) = x :=
  B.stay p _

def pickBranch (p : Level P) (c : Ink) : Map (request p) (branches p) :=
  deliver (B:=branches p) (p:=p) (branch p p c)

theorem picked (p : Level P) (c : Ink) :
    (pickBranch p c).read p (asked p) = branch p p c := delivered _

def spectrum (d : Map (branches p) B) (c : Ink) : Section B where
  val q := d.read q (branch p q c)
  restrict := by
    intro a b h
    exact (d.agree h (branch p b c)).trans (congrArg (d.read a) (branch_cut p h c))

theorem invisible (d : Map (branches p) B) (q : Level P)
    (miss : ¬ P.sees p q) (a b : Ink) :
    (spectrum d a).val q = (spectrum d b).val q := by
  simp [spectrum,branch,miss]

theorem via {X : Diagram P} (x : Row X p) (d : Map X B) :
    through (deliver x) d = deliver (p:=p) (B:=B) (d.read p x) := by
  apply same
  intro q t
  exact (d.agree _ x).symm

def relabel (p : Level P) (f : Ink → Ink) : Map (branches p) (branches p) where
  read i x := branch p i (f x.val)
  agree := by
    intro i j h x
    have v := branch_cut p h (f x.val)
    by_cases u : P.sees p i
    · exact v.trans (by simp [branches,branch,u] <;> rfl)
    · exact v.trans (by simp [branch,u] <;> rfl)

theorem relabel_p (p : Level P) (f : Ink → Ink) (c : Ink) :
    (relabel p f).read p (branch p p c) = branch p p (f c) := by
  change branch p p (f (branch p p c).val) = _
  rw [branch_here]

end Catena.Marks
