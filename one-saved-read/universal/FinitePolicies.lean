import FiniteJoins

/-! Compile a support map by finite search. The proof that some
    support exists is used only for a logical statement. Executable
    compilation takes an explicit map and its source enumeration. -/
namespace Catena.Universal.Finite

variable {A B X Y T : Catalogue}

def check (X : Catalogue) (p : X.val → Bool) : Test (C:=finite) X where
  accepts x := ∀ i, p (x i) = true
  support := by
    refine ⟨filter X p,Subtype.val,?_,?_⟩
    · intro T f g e
      exact funext fun i => Subtype.ext (congrFun e i)
    · intro T x
      constructor
      · intro h
        exact ⟨fun i => ⟨x i,h i⟩,rfl⟩
      · rintro ⟨a,rfl⟩ i
        exact (a i).property

def lookup (m : A.val → X.val) (x : X.val) : Option A.val :=
  A.values.find? fun a => decide (m a = x)

def member (m : A.val → X.val) (x : X.val) :=
  (lookup (A:=A) (X:=X) m x).isSome

theorem member_iff (m : A.val → X.val) (x : X.val) :
    member (A:=A) (X:=X) m x = true ↔ ∃ a, m a = x := by
  unfold member lookup
  rw [List.find?_isSome]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,of_decide_eq_true h⟩,fun ⟨a,h⟩ => ⟨a,A.member _,decide_eq_true h⟩⟩

/-- Extract a witness only from a successful finite search. -/
def recover (m : A.val → X.val) (x : X.val)
    (h : member (A:=A) (X:=X) m x = true) : {a // m a = x} :=
  match e : lookup (A:=A) (X:=X) m x with
  | none => False.elim (by unfold member at h; rw [e] at h; contradiction)
  | some a => ⟨a,of_decide_eq_true (List.find?_some (p:=fun b => decide (m b = x)) e)⟩

theorem tested (m : A.val → X.val) (x : T.val → X.val) :
    (check X (member (A:=A) (X:=X) m)).accepts (T:=T) x ↔
    ∃ k : T.val → A.val, (fun i => m (k i)) = x := by
  constructor
  · intro h
    let lift i := recover (A:=A) (X:=X) m (x i) (h i)
    exact ⟨fun i => (lift i).val,funext fun i => (lift i).property⟩
  · rintro ⟨k,rfl⟩ i
    exact (member_iff (A:=A) (X:=X) m _).mpr ⟨k i,rfl⟩

theorem every_supported (p : Test (C:=finite) X) :
    ∃ decideRow : X.val → Bool, ∀ {T : Catalogue} (x : T.val → X.val),
      (∀ i, decideRow (x i) = true) ↔ p.accepts (T:=T) x := by
  obtain ⟨A,m,_,hs⟩ := p.support
  refine ⟨member (A:=A) (X:=X) m,?_⟩
  intro T x
  exact (tested (A:=A) (X:=X) (T:=T) m x).trans (hs (T:=T) x).symm

/-- A ticket has one decision per possible request. -/
def power (A : Catalogue) : Power (C:=finite) A where
  obj := policies A
  member := check (both (policies A) A) fun p => p.1 p.2
  quoteTest := by
    intro X p
    obtain ⟨result,rule⟩ := every_supported (X:=both X A) p
    refine ⟨fun x a => result (x,a),?_⟩
    intro T x a
    exact rule (T:=T) (fun i => (x i,a i))
  ext := by
    intro X f g same
    refine funext fun x => funext fun a => Bool.eq_iff_iff.mpr ?_
    have e := same (T:=done) (fun _ => x) (fun _ => a)
    exact ⟨fun h => (e.mp (fun _ => h)) (),fun h => (e.mpr (fun _ => h)) ()⟩

theorem finite_offline : Offline finite := fun A => ⟨issued (power A),deploy (power A)⟩

theorem finite_topos : Elementary finite := fundamental.mp ⟨finite_joins,finite_offline⟩

end Catena.Universal.Finite
