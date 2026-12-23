import TableCompiler

/-! Check an ordinary pair of possibly partial and ambiguous row
    lists. First match wins. Reject omissions and cross-view conflicts
    before emitting the first instruction. No function is an operand. -/
set_option backward.match.sparseCases false
namespace Catena.Instructions

open Catena.Universal Catena.Universal.Views Catena.Universal.Views.Formats

universe u v
variable {A B : Site} {K : Kit} {C : Frame.{u,v}}


def total {X : Finite.Catalogue} {Z : Type} (f : X.val → Option Z) :=
  X.values.all fun i => (f i).isSome

theorem defined {X : Finite.Catalogue} {Z : Type} {f : X.val → Option Z}
    (h : total (X:=X) f = true) (i : X.val) :
    (f i).isSome = true := List.all_eq_true.mp h i (X.member i)

def decode (rs : Rows A B) : Option (Move A B) :=
  if a : total (X:=A.owner) rs.run = true then
    if b : total (X:=A.guest) rs.read = true then
      let f (i) := (rs.run i).get (defined a i)
      let g (j) := (rs.read j).get (defined b j)
      have ok : Emits rs f g :=
        ⟨fun _ => (Option.some_get _).symm,fun _ => (Option.some_get _).symm⟩
      some ⟨f,g,(table_language _ _).mp ⟨rs,ok⟩⟩
    else none
  else none

theorem readback (rs : Rows A B) (f : Move A B) :
    decode rs = some f ↔ Emits rs f.owner f.guest := by
  constructor
  · unfold decode
    split
    · split
      · intro e
        cases e
        exact ⟨fun _ => (Option.some_get _).symm,fun _ => (Option.some_get _).symm⟩
      · intro e;contradiction
    · intro e;contradiction
  · rintro ⟨h,k⟩
    have a : total (X:=A.owner) rs.run = true :=
      List.all_eq_true.mpr fun i _ => Option.isSome_iff_exists.mpr ⟨_,h i⟩
    have b : total (X:=A.guest) rs.read = true :=
      List.all_eq_true.mpr fun i _ => Option.isSome_iff_exists.mpr ⟨_,k i⟩
    rw [decode,dite_eq_left a,dite_eq_left b]
    apply congrArg some
    exact Views.ext (fun i => Option.some.inj ((Option.some_get _).trans (h i)))
      (fun i => Option.some.inj ((Option.some_get _).trans (k i)))

def emit (rs : Rows A B) := (decode rs).map compile

theorem accepts (rs : Rows A B) (code : List (Edit A B)) :
    emit rs = some code ↔
      ∃ f : Move A B, Emits rs f.owner f.guest ∧ compile f = code := by
  rw [emit,Option.map_eq_some_iff]
  simp only [readback]

theorem rejects (rs : Rows A B) :
    emit rs = none ↔ ¬ ∃ f g, Emits rs f g := by
  constructor
  · rintro e ⟨f,g,h⟩
    let m : Move A B := ⟨f,g,(table_language _ _).mp ⟨rs,h⟩⟩
    have := (accepts rs (compile m)).mpr ⟨m,h,rfl⟩
    rw [e] at this
    contradiction
  · intro e
    cases h : emit rs with
    | none => rfl
    | some code =>
      obtain ⟨m,t,_⟩ := (accepts _ _).mp h
      exact (e ⟨_,_,t⟩).elim

end Catena.Instructions
