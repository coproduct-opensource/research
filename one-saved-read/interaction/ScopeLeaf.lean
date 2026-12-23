import ScopeMask

/-! The only lowered effect is one vetted ARM64 leaf. The two changed
    grant words are private control state. The observable edit, charged
    writes and answer agree with an authorized call on the original. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {bs image : List UInt8}

/-- The host must compare the linked bytes before dispatch and keep the
    block exclusive. A malformed or substituted raw route never starts. -/
def issue (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (bs image : List UInt8) (raw : Word) : Option (Trace n) := do
  if !Arm.bind image then Option.none else
  let x ← checkedRun a c t j.input (liveAt j) bs
  if raw = code x.route then some x else Option.none

def prepare (t : Term n) (j : Job n) (x : Trace n) :=
  mask j.mem (budget (normalize t) j x.answer)

def dispatchArm (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (bs image : List UInt8) (raw : Word) (s : Arm.Core) : Option (Trace n × Output) := do
  let x ← issue a c t j bs image raw
  let o ← Arm.execute image (prepare t j x) j.req raw s
  return (x,o)

theorem issue_iff (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n)
    (bs image : List UInt8) (raw : Word) (x : Trace n) :
    issue a c t j bs image raw = some x ↔
    Arm.bind image = true ∧ (Fits n ∧ bs = emit (normalize t) ∧ Admitted c t) ∧
    x = choose a c t j ∧ raw = code x.route := by
  unfold issue
  cases f : Arm.bind image
  · simp
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,true_and]
    cases k : checkedRun a c t j.input (liveAt j) bs with
    | none =>
      constructor
      · intro h; contradiction
      · rintro ⟨e,rfl,_⟩
        cases k.symm.trans ((admitted_call a j.input (liveAt j) bs _).mpr ⟨e,rfl⟩)
    | some v =>
      obtain ⟨h,e⟩ := (admitted_call _ _ _ _ _).mp k
      change (if raw = code v.route then some v else Option.none) = some x ↔ _
      change v = choose a c t j at e
      subst v
      split
      · rename_i q
        constructor
        · intro u
          cases u
          exact ⟨h,rfl,q⟩
        · rintro ⟨_,rfl,_⟩;rfl
      · rename_i q
        exact ⟨(fun u => nomatch u),fun ⟨_,e,x⟩ => (q (by rw [← e];exact x)).elim⟩

theorem chosen (h : Admitted c t) (a : Audit.Batch n) (j : Job n) :
    (choose a c t j).answer = j.input.2 ∧
    prepare t j (choose a c t j) = block (normalize t) j := by
  unfold choose
  rw [erased a h]
  exact ⟨rfl,rfl⟩

def effectiveCall (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n) :=
  applyRequest j.mem j.req (choose a c t j).route

theorem transfer (h : Admitted c t) (a : Audit.Batch n) (j : Job n) :
    applyRequest (block (normalize t) j) j.req (choose a c t j).route =
      effectiveCall a c t j := by
  by_cases e : (choose a c t j).route = .refuse
  · unfold effectiveCall
    rw [e]; rfl
  · exact permitted_origin _ ((permitted_exactly _ _ _ _).mpr (route_allowed h j e))

theorem run_leaf (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (b : Fits n) (ok : Arm.bind image = true) (s : Arm.Core) :
    dispatchArm a c t j (emit (normalize t)) image (code (choose a c t j).route) s =
      some (choose a c t j,effectiveCall a c t j) := by
  have p := (issue_iff a c t j _ image _ _).mpr ⟨ok,⟨b,rfl,h⟩,rfl,rfl⟩
  rw [dispatchArm,p]
  change Option.bind (Arm.execute image (prepare _ _ (choose a c t j)) j.req _ s)
    (fun x => some (choose a c t j,x)) = _
  rw [Arm.machine ok,commit,parses,(chosen h a j).2,transfer h]
  rfl

end Catena.Custody
