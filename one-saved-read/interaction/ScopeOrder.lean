import ScopeBalance

/-! The operational grammar chooses a possible stopping point.
    The normalized test reconstructs initial segments of the unique
    reply and evaluates the store at the specified lengths. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def Ordered (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) (j : Job n) (r : Entry n) :=
  Follows (choose a c t j) j.mem j.req r.moment ∧
    applyAll j.mem r.moment.events = r.post

def compatible (x : Trace n) (o : Output) : Moment n → Prop
  | .start => True
  | .issued z => z = x.handle
  | .reads z ps => z = x.handle ∧ x.probes.take ps.length = ps
  | .custody y xs Option.none => y = x ∧ o.events.take xs.length = xs
  | .custody y xs (some v) => y = x ∧ o = ⟨v,xs⟩

def projectWrites (m : Memory) : List Access → Memory
  | [] => m
  | .read .. :: tail => projectWrites m tail
  | .write i v :: tail => projectWrites (put m i v) tail

def graphReply (c : Audit.Terms n) (s : Signature n) (u : Audit.Form s.plan) (j : Job n) :=
  readBack c s u j.input (liveAt j)

def Extends (c : Audit.Terms n) (s : Signature n) (u : Audit.Form s.plan)
    (j : Job n) (r : Entry n) :=
  let x := graphReply c s u j
  compatible x (applyRequest (block s j) j.req x.route) r.moment ∧
    (∀ i, r.post i = projectWrites j.mem r.moment.events i)

theorem project_writes (m : Memory) (xs : List Access) :
    projectWrites m xs = applyAll m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons e tail ih => cases e <;> exact ih _

theorem initial_iff {X : Type} (u v : List X) :
    u <+: v ↔ v.take u.length = u := by
  constructor
  · rintro ⟨_,rfl⟩
    exact List.take_left
  · intro e
    exact e ▸ List.take_prefix u.length v

theorem indexed_iff (x : Trace n) (m : Memory) (p : Request) (z : Moment n) :
    Follows x m p z ↔ compatible x (applyRequest m p x.route) z := by
  constructor
  · intro h
    cases h with
    | start => trivial
    | issued => rfl
    | reads e => exact ⟨rfl,(initial_iff _ _).mp e⟩
    | custody e => exact ⟨rfl,(initial_iff _ _).mp e⟩
    | exit => exact ⟨rfl,rfl⟩
  · cases z with
    | start => exact fun _ => .start
    | issued i => intro h; change i = _ at h; subst i; exact .issued
    | reads i ps =>
      rintro ⟨rfl,e⟩
      exact .reads ((initial_iff _ _).mpr e)
    | custody y xs v =>
      cases v with
      | none => rintro ⟨rfl,e⟩; exact .custody ((initial_iff _ _).mpr e)
      | some v =>
        rintro ⟨rfl,e⟩
        have b := congrArg Output.answer e
        have f := congrArg Output.events e
        exact (by rw [← show _ = v from b,← show _ = xs from f]; exact .exit)

theorem order_iff (a : Audit.Batch n) (h : Admitted c t) (j : Job n) (r : Entry n) :
    Ordered a c t j r ↔ Extends c (normalize t) (admitted_form h) j r := by
  unfold Extends Ordered graphReply choose
  dsimp only
  erw [indexed_iff,recovered,← erased a h]
  rw [show applyRequest (block (normalize t) j) j.req (source a c t j.input (liveAt j)).route =
    applyRequest j.mem j.req (source a c t j.input (liveAt j)).route from transfer h a j,
    project_writes]
  exact and_congr Iff.rfl ⟨fun e i => congrFun e.symm i,fun f => (funext f).symm⟩

theorem ordered (v : Path a c t j r) : Ordered a c t j r :=
  ⟨v.1,(congrArg Entry.post v.2).symm⟩

end Catena.Custody
