import ScopeFive

/-! Sample a review without executing later probes. Sample an edit
    using the current native control words. The logical observation
    keeps the owner's unchanged rights outside the private loan. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

theorem shortened (f : Fin n → Bool) (xs : Audit.Tape n) (k : Nat) :
    (scan f (xs.take k)).1 = (scan f xs).1.take k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons i xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.take_succ_cons,scan,scan]
      cases e : f i
      · simp
      · simp [ih]

def peek (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (bs : List UInt8) (k : Nat) : Option (Entry n) :=
  let z := Audit.handle t.plan j.input.1
  (load z bs).map fun js =>
    record c.price j.mem (.reads z (scan (Audit.cell a j.input) (js.take k)).1)

theorem observing (a : Audit.Batch n) (h : Admitted c t) (j : Job n)
    (b : Fits n) (k : Nat) :
    peek a c t j (emit (normalize t)) k =
    some (record c.price j.mem (.reads (choose a c t j).handle
      ((choose a c t j).probes.take k))) := by
  have d := compiled a h b j.input (liveAt j)
  rw [interpret,load_row b _ (admitted_form h),Option.map_some] at d
  unfold peek choose
  dsimp only
  rw [load_row b _ (admitted_form h),Option.map_some,shortened,← Option.some.inj d]
  rfl

def material (t : Term n) (j : Job n) (x : Trace n)
    (xs : List Access) (ret : Option Word) : Entry n :=
  let post := project j.mem (applyAll (prepare t j x) xs)
  ⟨.custody x xs ret,post,x.bill,count xs,witness post xs⟩

theorem correct_price (h : Admitted c t) (a : Audit.Batch n) (j : Job n) :
    let x := choose a c t j
    x.bill = Audit.pay c.price (x.probes.map Prod.fst) := by
  unfold choose
  rw [erased a h]
  simp [publicRun,trace,Function.comp_def]

theorem observe_memory {x : Trace n} (e : x.bill = Audit.pay c.price (x.probes.map Prod.fst))
    (t : Term n) (j : Job n) (ret : Option Word) (k : Cut j.mem j.req x.route xs) :
    material t j x xs ret = record c.price j.mem (.custody x xs ret) := by
  have m : x.bill = (Moment.custody x xs ret).meter c.price := by
    rw [e]
    simp only [Audit.pay,List.map_map,Function.comp_def,Moment.meter]
    rfl
  unfold material prepare
  rw [logical_memory _ k,single_debit k,m]
  rfl

theorem from_output (h : Admitted c t) (a : Audit.Batch n) (j : Job n) (bs : List UInt8)
    (b : Fits n) :
    bs = emit (normalize t) →
    checkedRun a c t j.input (liveAt j) bs = some (choose a c t j) :=
  fun e => (admitted_call _ _ _ _ _).mpr ⟨⟨b,e,h⟩,rfl⟩

end Catena.Custody
