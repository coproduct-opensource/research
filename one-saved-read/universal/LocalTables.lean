import RecordLimits

/-! The executable reading of full programmability. A private
    answer is usable only if its report agrees with a separate
    public lookup. First matching rows win. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

def findRow {U V : Type} [DecidableEq U] (x : U) : List (U × V) → Option V
  | [] => none
  | (i,y) :: rows => if x = i then some y else findRow x rows

theorem hit {U V : Type} [DecidableEq U] {x : U} {ys : List U} (f : U → V)
    (h : x ∈ ys) : findRow x (ys.map fun i => (i,f i)) = some (f x) := by
  induction ys with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons i ys ih =>
    rw [List.map_cons,findRow]
    split
    · subst i; rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

structure Rows (X Y : Site) where
  owners : List (X.owner.val × Y.owner.val)
  guests : List (X.guest.val × Y.guest.val)

def Rows.read (c : Rows X Y) (y : X.guest.val) := findRow y c.guests

def Rows.run (c : Rows X Y) (x : X.owner.val) : Option Y.owner.val := do
  let a ← findRow x c.owners
  let b ← c.read (X.report x)
  if Y.report a = b then some a else none

theorem checked {c : Rows X Y} {x : X.owner.val} {a : Y.owner.val} :
    c.run x = some a ↔
      findRow x c.owners = some a ∧ c.read (X.report x) = some (Y.report a) := by
  unfold Rows.run
  cases e : findRow x c.owners with
  | none => simp
  | some b =>
    cases k : c.read (X.report x) with
    | none => simp
    | some z =>
      by_cases w : Y.report b = z
      · subst z; simp; exact fun h => congrArg Y.report h
      · simp [w]
        intro h
        subst a
        exact Ne.symm w

def Emits (c : Rows X Y) (f : X.owner.val → Y.owner.val)
    (g : X.guest.val → Y.guest.val) :=
  (∀ x, c.run x = some (f x)) ∧ ∀ y, c.read y = some (g y)

def writeRows (f : Move X Y) : Rows X Y :=
  ⟨X.owner.values.map (fun i => (i,f.owner i)),X.guest.values.map (fun i => (i,f.guest i))⟩

theorem reads (f : Move X Y) : Emits (writeRows f) f.owner f.guest := by
  have w (y) : (writeRows f).read y = some (f.guest y) :=
    hit f.guest (X.guest.member y)
  exact ⟨fun x => checked.mpr ⟨hit f.owner (X.owner.member x),
    (w _).trans (congrArg some (f.preserves x).symm)⟩,w⟩

theorem table_language (f : X.owner.val → Y.owner.val) (g : X.guest.val → Y.guest.val) :
    (∃ c : Rows X Y, Emits c f g) ↔ ∀ x, Y.report (f x) = g (X.report x) := by
  constructor
  · rintro ⟨c,l,r⟩ x
    exact Option.some.inj ((checked.mp (l x)).2.symm.trans (r _))
  · intro law
    exact ⟨_,reads (X:=X) (Y:=Y) ⟨f,g,law⟩⟩

end Catena.Universal.Views.Formats
