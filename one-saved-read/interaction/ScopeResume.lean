import ScopeProgress

/-! Recovery can deliver a lost response only after sealing. It
    releases the same projections as a normal return. A held
    unsealed block stays private, with its reservation consumed. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def reentry (j : Job n) (r : Entry n) : Memory :=
  match recover r.post with
  | .closed _ _ => r.post
  | _ => j.mem

theorem closed_cut (ad : Admitted c t) (v : Path a c t j r) (e : Fresh j.mem)
    {p : Request} {q : Route} (d : recover r.post = .closed p q) :
    p = j.req ∧ q = (choose a c t j).route ∧ Mandate a t j q ∧
    r.post = after j.mem j.req q ∧ r.stamp = some (p,q) := by
  have k := (along _ _ _ v.1).2
  have f := k.1
  rw [← (ordered v).2,status f e] at d
  split at d
  · contradiction
  · rename_i y
    split at d
    · rename_i z
      obtain ⟨rfl,rfl⟩ := Finding.closed.inj d
      have g : r.moment.events ≠ [] := by intro m;rw [m] at y;contradiction
      have m := (authorize ad v).2.2 g
      have l := k.2.1.resolve_right m.1.1
      have h := (began f g).1
      obtain ⟨w,_,b⟩ := completed h
      have x : r.post = after j.mem j.req r.moment.route :=
        (ordered v).2.symm.trans (congrArg (applyAll j.mem) z)
      refine ⟨rfl,l,m,x,?_⟩
      rw [(accountable v).2.2,x,fresh_stamp g b h.1,w]
    · contradiction

theorem held_view (h : recover r.post = .held) (j : Job n) :
    reentry j r = j.mem := by rw [reentry,h]

theorem same_tariff {x : Trace n} {y : Moment n} (p0 : Audit.Price n)
    (f : Follows x m p y) (g : y.events ≠ []) :
    tariff p0 (.custody x [] Option.none) = tariff p0 y := by
  cases f with
  | start | issued | reads => exact (g rfl).elim
  | custody | exit => rfl

theorem resumed (h : Admitted c t) (v : Path a c t j r) (e : Fresh j.mem) :
    reentry j r = j.mem ∨
      ∃ z, Path a c t j z ∧ z.moment.reply.isSome = true ∧
        released j z = reentry j r ∧ z.stamp = r.stamp ∧ z.charge = r.charge ∧ z.debit = r.debit := by
  unfold reentry
  cases d : recover r.post with
  | clear | held => exact .inl rfl
  | closed p q =>
    obtain ⟨u,x,m,post,s⟩ := closed_cut h v e d
    subst p q
    let a0 := choose a c t j
    let z := record c.price j.mem (.custody a0 (effectiveCall a c t j).events
      (some (effectiveCall a c t j).answer))
    have l : Path a c t j z := path_at .exit
    have zp : z.post = r.post := post.symm
    have stamp := closed_cut h l e (p:=j.req) (q:=a0.route) (zp ▸ d)
    have g : r.moment.events ≠ [] := by
      intro y
      rw [← (ordered v).2,y] at d
      have o : recover (applyAll j.mem []) = .clear := known e
      rw [o] at d
      contradiction
    refine .inr ⟨z,l,rfl,zp,stamp.2.2.2.2.trans s.symm,?_,?_⟩
    · rw [(conserve h l).1,(conserve h v).1]
      exact same_tariff _ v.1 g
    · exact Nat.add_right_cancel (m:=remaining r.post)
        (by rw [← zp,(conserve h l).2.2.2.2.1,zp]; exact (conserve h v).2.2.2.2.1.symm)

end Catena.Custody
