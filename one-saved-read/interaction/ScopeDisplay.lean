import ScopeJournal

/-! The release policy is stated against the unoptimized source.
    The equations do not grant the implementation the ability to
    read all calibration rows. It must use paid probes instead. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def consent (a : Audit.Batch n) (t : Term n) (j : Job n) (q : Route) :=
  perform (offer j.mem j.req) q && (List.finRange n).all (Audit.cell a j.input) &&
    perform (rightAt j.action) q && perform j.limit q &&
    t.guards.all (fun o => perform o q)

theorem actual_consent (a : Audit.Batch n) (t : Term n) (j : Job n) (q : Route) :
    consent a t j q = true ↔ Mandate a t j q := by
  have k : (List.finRange n).all (Audit.cell a j.input) = true ↔ Audit.Good a j.input := by
    rw [List.all_eq_true]
    exact ⟨fun f i => (Audit.passed_iff _ _).mp (f i (List.mem_finRange _)),
      fun f i _ => (Audit.passed_iff _ _).mpr (f i)⟩
  rw [consent]
  simp only [Bool.and_eq_true_iff,k,offer_iff,List.all_eq_true,Mandate,and_assoc]

def paidOut (v : Route → Bool) (x : Moment n) (q : Route) :=
  x.reply.isSome && decide (x.route = q) && v q

def tellOriginal (v : Route → Bool) (j : Job n) (r : Entry n) : Option Patch :=
  if paidOut v r.moment .share then some (patch j.req) else Option.none

def tellCopy (v : Route → Bool) (j : Job n) (r : Entry n) : Option Copy :=
  if paidOut v r.moment .copy then some (patch j.req,visible j.mem) else Option.none

def released (j : Job n) (r : Entry n) : Memory :=
  if r.moment.reply.isSome then r.post else j.mem

theorem tell_iff (h : Authorized a c t j r) (d : r.moment.reply.isSome = true)
    (q : Route) (e : q ≠ .refuse) :
    paidOut (consent a t j) r.moment q = true ↔
      r.moment.route = q ∧ Permitted j.mem j.req r.moment.route := by
  simp only [paidOut,d,Bool.true_and,Bool.and_eq_true_iff,decide_eq_true_eq,actual_consent]
  constructor
  · rintro ⟨rfl,m⟩
    exact ⟨rfl,m.1⟩
  · rintro ⟨rfl,_⟩
    exact ⟨rfl,h.2.1 e⟩

theorem same_if {p q : Prop} {X : Type} [Decidable p] [Decidable q]
    (v : p ↔ q) (b d : X) : (if p then b else d) = if q then b else d := by
  by_cases k : p
  · rw [ite_eq_left k,ite_eq_left (v.mp k)]
  · rw [ite_eq_right k,ite_eq_right (mt v.mpr k)]

theorem disclosure (h : Admitted c t) (v : Path a c t j r) :
    shared (released j r) =
      originalView (shared j.mem) (tellOriginal (consent a t j) j r) ∧
    separate (released j r) =
      privateView (separate j.mem) (tellCopy (consent a t j) j r) := by
  have auth := authorize h v
  cases d : r.moment.reply.isSome with
  | false =>
    simp [released,tellOriginal,tellCopy,paidOut,d,originalView,privateView]
  | true =>
    have f : r.moment.reply ≠ Option.none := fun e => by rw [e] at d; contradiction
    have e : r.post = after j.mem j.req r.moment.route := by
      rw [← (ordered v).2,(along _ _ _ v.1).2.2.2 f]
      rfl
    have x : tellOriginal (consent a t j) j r =
        originalRelease j.mem j.req r.moment.route := by
      exact same_if ((tell_iff auth d .share (by decide)).trans visible_iff.symm) _ _
    have y : tellCopy (consent a t j) j r =
        privateRelease j.mem j.req r.moment.route := by
      exact same_if ((tell_iff auth d .copy (by decide)).trans private_iff.symm) _ _
    rw [released,ite_eq_left d,e,x,y]
    exact release _ _ _

theorem consent_eq (a : Audit.Batch n) (t : Term n) (j : Job n) :
    consent a t j = perform (rightsOf (normalize t) j) :=
  funext fun q => Bool.eq_iff_iff.mpr
    ((actual_consent a t j q).trans (justified a t j q).symm)

end Catena.Custody
