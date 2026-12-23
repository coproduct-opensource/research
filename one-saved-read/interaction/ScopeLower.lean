import ScopeSampling

/-! An actual run, stopped at one requested boundary. An input error
    at installation has no effect. Refusing a changed decision at
    dispatch still carries the audit charge. These states are reached
    along one execution, not requests to run that execution again. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

inductive When where
  | initial
  | dispatch
  | probe (limit : Nat)
  | instruction (limit : Nat)
  | returned

structure Device where
  bytes : List UInt8
  image : List UInt8
  scratch : Arm.Core
  substitute : Option Word

def rawFor (d : Device) (x : Trace n) := d.substitute.getD (code x.route)

def later (j : Job n) (t : Term n) (d : Device) (x : Trace n)
    (limit : Option Nat) : Option (Entry n) :=
  let raw := rawFor d x
  if raw = code x.route then
    match limit with
    | some k => (stopAt d.image (prepare t j x) j.req raw d.scratch k).map
        fun xs => material t j x xs Option.none
    | Option.none => (Arm.execute d.image (prepare t j x) j.req raw d.scratch).map
        fun out => material t j x out.events (some out.answer)
  else some (material t j x [] Option.none)

def drive (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (d : Device) (k : When) : Option (Entry n) :=
  if check c t d.bytes && Arm.bind d.image then
    let z := Audit.handle t.plan j.input.1
    let afterReview := fun limit =>
      (interpret c.price z (Audit.cell a j.input) (liveAt j) d.bytes).bind
        fun x => later j t d x limit
    match k with
    | .initial => some (record c.price j.mem .start)
    | .dispatch => some (record c.price j.mem (.issued z))
    | .probe k => peek a c t j d.bytes k
    | .instruction k => afterReview (some k)
    | .returned => afterReview Option.none
  else Option.none

def Realized (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) : Behavior n :=
  fun j r => ∃ d k, drive a c t j d k = some r

theorem path_at {x : Moment n} (h : Follows (choose a c t j) j.mem j.req x) :
    Path a c t j (record c.price j.mem x) := ⟨h,rfl⟩

theorem material_path (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (v : Option Word) (k : Follows (choose a c t j) j.mem j.req
      (.custody (choose a c t j) xs v)) :
    Path a c t j (material t j (choose a c t j) xs v) := by
  rw [observe_memory (correct_price h a j) t j _ (show Cut j.mem j.req
    (choose a c t j).route xs from (along _ _ _ k).2.1)]
  exact path_at k

theorem later_path (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (d : Device) (b : Fits n) (ok : Arm.bind d.image = true) (k : Option Nat) :
    ∃ r, later j t d (choose a c t j) k = some r ∧ Path a c t j r := by
  unfold later
  dsimp only
  split
  · rename_i raw
    rw [raw]
    cases k with
    | some k =>
      have q := (issue_iff a c t j _ d.image _ _).mpr ⟨ok,⟨b,rfl,h⟩,rfl,rfl⟩
      obtain ⟨xs,z,g,_⟩ := every_instruction q d.scratch k
      simp only [z,Option.map_some]
      exact ⟨_,rfl,material_path h a j _ (.custody g)⟩
    | none =>
      simp only [Arm.machine ok,commit,parses,(chosen h a j).2,transfer h,Option.map_some]
      exact ⟨_,rfl,material_path h a j _ .exit⟩
  · exact ⟨_,rfl,material_path h a j _ (.custody List.nil_prefix)⟩

theorem invoked (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (d : Device) (b : Fits n) (ok : Arm.bind d.image = true) (e : d.bytes = emit (normalize t))
    (k : When) :
    ∃ r, drive a c t j d k = some r ∧ Path a c t j r := by
  have v := (checks c t _).mpr ⟨b,e,h⟩
  rw [drive.eq_def,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨v,ok⟩)]
  dsimp only
  rw [e]
  cases k with
  | initial => exact ⟨_,rfl,path_at .start⟩
  | dispatch => exact ⟨_,rfl,path_at .issued⟩
  | probe k =>
    exact ⟨_,observing a h j b k,path_at (.reads (List.take_prefix _ _))⟩
  | instruction k =>
    dsimp only
    rw [compiled a h b]
    exact later_path h a j d b ok (some k)
  | returned =>
    dsimp only
    rw [compiled a h b]
    exact later_path h a j d b ok Option.none

theorem realization (y : Realized a c t j r) : Admitted c t ∧ Path a c t j r := by
  obtain ⟨d,k,z⟩ := y
  cases e : check c t d.bytes && Arm.bind d.image with
  | false =>
    rw [drive.eq_def,ite_eq_right (by rw [e];decide)] at z
    contradiction
  | true =>
    obtain ⟨v,ok⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨b,l,h⟩ := (checks _ _ _).mp v
    obtain ⟨_,q,p⟩ := invoked h a j d b ok l k
    exact ⟨h,Option.some.inj (q.symm.trans z) ▸ p⟩

end Catena.Custody
