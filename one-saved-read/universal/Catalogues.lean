import ObservationFrame

/-! Operational data for finite interfaces. Enumeration may contain
    duplicates and may be empty. All decision procedures use this data. -/
namespace Catena.Universal.Finite

structure Catalogue where
  val : Type
  values : List val
  member : ∀ x, x ∈ values
  eq : DecidableEq val

variable {X Y A B D : Catalogue}

instance eqEntry (X : Catalogue) : DecidableEq X.val := X.eq

def done : Catalogue := ⟨Unit,[()],fun _ => .head _,inferInstance⟩
def bit : Catalogue := ⟨Bool,[false,true],by intro b; cases b <;> decide,inferInstance⟩
def slots (n : Nat) : Catalogue := ⟨Fin n,List.finRange n,List.mem_finRange,inferInstance⟩

def both (A B : Catalogue) : Catalogue where
  val := A.val × B.val
  values := A.values.flatMap fun a => B.values.map (Prod.mk a)
  member x := List.mem_flatMap.mpr
    ⟨x.1,A.member _,List.mem_map.mpr ⟨x.2,B.member _,rfl⟩⟩
  eq := inferInstance

def filter (X : Catalogue) (p : X.val → Bool) : Catalogue where
  val := { x // p x = true }
  values := (X.values.filter p).attach.map fun y => ⟨y.val,(List.mem_filter.mp y.property).2⟩
  member x := by
    let y := (⟨x.val,List.mem_filter.mpr ⟨X.member _,x.property⟩⟩ :
      {a // a ∈ X.values.filter p})
    exact List.mem_map.mpr ⟨y,List.mem_attach _ _,rfl⟩
  eq := inferInstance

/-- Enumerate functions to Bool by setting one row at a time. Only
    needed to establish closure of the model. A peer checks one row. -/
def decisions (A : Catalogue) : List A.val → List (A.val → Bool)
  | [] => [fun _ => false]
  | x :: xs => (decisions A xs).flatMap fun f =>
    [fun a => if a = x then false else f a,fun a => if a = x then true else f a]

theorem represent_on (A : Catalogue) (p : A.val → Bool) (xs : List A.val) :
    ∃ q ∈ decisions A xs, ∀ x ∈ xs, q x = p x := by
  induction xs with
  | nil => exact ⟨_,.head _,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨q,hq,yes⟩ := ih
    refine ⟨fun a => if a = x then p x else q a,List.mem_flatMap.mpr ⟨q,hq,?_⟩,?_⟩
    · cases p x
      · exact .head _
      · exact .tail _ (.head _)
    · intro a h
      dsimp only
      split
      · subst a; rfl
      · exact yes a ((List.mem_cons.mp h).resolve_left (by assumption))

theorem decisions_cover (A : Catalogue) (p : A.val → Bool) :
    p ∈ decisions A A.values := by
  obtain ⟨q,hq,h⟩ := represent_on A p A.values
  exact (funext fun x => h x (A.member x)) ▸ hq

def testEq (A : Catalogue) : DecidableEq (A.val → Bool) := fun p q =>
  if h : A.values.all (fun x => decide (p x = q x)) = true then
    .isTrue (funext fun x => of_decide_eq_true (List.all_eq_true.mp h x (A.member x)))
  else
    .isFalse (fun e => h (List.all_eq_true.mpr fun x _ => decide_eq_true (congrFun e x)))

def policies (A : Catalogue) : Catalogue :=
  ⟨A.val → Bool,decisions A A.values,decisions_cover A,testEq A⟩

def finite : Frame where
  Obj := Catalogue
  Term A B := A.val → B.val
  ident _ := id
  comp f g := fun x => g (f x)
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := done
  forget _ := fun _ => ()
  trivial _ := rfl
  joint := both
  first _ _ := Prod.fst
  second _ _ := Prod.snd
  pack f g x := (f x,g x)
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

end Catena.Universal.Finite
