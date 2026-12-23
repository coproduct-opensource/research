import ScopeOrder

/-! Evidence of a reservation, evidence of a request and evidence of
    completion have different times. A receipt inherited from a
    previous call can never settle a second call. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def Answerable (j : Job n) (r : Entry n) :=
  (Data r.moment.events → log r.post = j.req) ∧
  (r.moment.events ≠ [] → claim r.post = code r.moment.route ∧ claim r.post ≠ 0 ∧
    (receipt r.post ≠ 0 ↔ r.moment.events = changes j.mem j.req r.moment.route) ∧
    (receipt r.post ≠ 0 → receipt r.post = claim r.post ∧ log r.post = j.req)) ∧
  r.stamp = witness r.post r.moment.events

inductive Journal (j : Job n) (r : Entry n) : Prop where
  | idle (h : r.moment.events = []) (k : r.stamp = Option.none)
  | openClaim (h : r.moment.events ≠ [])
      (k : r.moment.events ≠ changes j.mem j.req r.moment.route)
      (x : r.moment.route ≠ .refuse) (y : claim r.post = code r.moment.route)
      (e : receipt r.post = 0) (v : r.stamp = Option.none)
  | settled (h : r.moment.events = changes j.mem j.req r.moment.route)
      (x : r.moment.route ≠ .refuse) (y : claim r.post = code r.moment.route)
      (e : receipt r.post = code r.moment.route) (f : log r.post = j.req)
      (v : r.stamp = some (j.req,r.moment.route))

def Recorded (j : Job n) (r : Entry n) :=
  Journal j r ∧ ∀ e ∈ r.moment.events, touches e → log r.post = j.req

theorem fresh_stamp (x : xs ≠ []) (h : receipt m = code q) (b : q ≠ .refuse) :
    witness m xs = some (log m,q) := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    have e := (supported _).mpr b
    simp only [witness,List.isEmpty_cons,h,Bool.false_or,decide_eq_true_eq,ite_eq_right e,parses]

theorem record_exact (j : Job n) (r : Entry n) :
    Answerable j r ↔ Recorded j r := by
  constructor
  · rintro ⟨l,h,k⟩
    refine ⟨?_,fun e m v => l ⟨e,m,v⟩⟩
    by_cases g : r.moment.events = []
    · exact .idle g (by rw [k,g];rfl)
    obtain ⟨x,y,z,u⟩ := h g
    have b := (supported _).mp (show code r.moment.route ≠ 0 by rwa [← x])
    by_cases q : receipt r.post = 0
    · exact .openClaim g (fun h => (z.mpr h) q) b x q (by simp [k,witness,q])
    obtain ⟨e,f⟩ := u q
    exact .settled (z.mp q) b x (e.trans x) f
      (k.trans ((fresh_stamp g (e.trans x) b).trans (congrArg (fun s => some (s,_)) f)))
  · rintro ⟨jrn,l⟩
    refine ⟨fun ⟨e,h,t⟩ => l e h t,?_⟩
    cases jrn with
    | idle h k => exact ⟨fun x => (x h).elim,by rw [h,k];rfl⟩
    | openClaim _ l u v x y =>
      exact ⟨fun _ => ⟨v,fun w => (supported _).mpr u (v.symm.trans w),
        ⟨fun b => (b x).elim,fun g => (l g).elim⟩,fun k => (k x).elim⟩,by simp [y,witness,x]⟩
    | settled h u v x f y =>
      have b := (supported _).mpr u
      have g : r.moment.events ≠ [] := by rw [h];intro l;contradiction
      exact ⟨fun _ => ⟨v,fun e => b (v.symm.trans e),
        ⟨fun _ => h,fun _ e => b (x.symm.trans e)⟩,fun _ => ⟨x.trans v.symm,f⟩⟩,
        by rw [fresh_stamp g x u,f,y]⟩

theorem accountable (v : Path a c t j r) : Answerable j r := by
  have h := (along _ _ _ v.1).2.1
  rw [v.2]
  refine ⟨fun e => (journal h e).1,?_,rfl⟩
  intro e
  have ok := (began h e).1
  obtain ⟨l,u⟩ := charged h e
  have q := sealed_iff h ok.2.1
  refine ⟨l,u,?_,?_⟩
  · rw [accepted ok] at q
    exact q.trans ⟨And.right,fun k => ⟨ok,k⟩⟩
  · intro b
    have eq := (q.mp b).2
    obtain ⟨f,g,k⟩ := completed ok
    change receipt (applyAll j.mem r.moment.events) =
      claim (applyAll j.mem r.moment.events) ∧ log (applyAll j.mem r.moment.events) = _
    generalize r.moment.events = ys at eq ⊢
    rw [eq]
    exact ⟨k.trans g.symm,f⟩

end Catena.Custody
