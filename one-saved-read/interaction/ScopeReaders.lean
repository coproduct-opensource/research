import ScopeDisplay

/-! Disclosure to each reader at its own clock. The reviewer can see
    exactly which probes were paid. The dispatcher cannot see their
    count. The client is told only the verdict. No machine latency
    or private custody state appears on these channels. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

variable {k : Job n} {z : Entry n}

def Private (c : Audit.Terms n) (j k : Job n) (u : Audit.Reader) :=
  c.privatePair j.input k.input u = true

def Selects (c : Audit.Terms n) (j : Job n) (r : Entry n) (k : Job n) (z : Entry n) :=
  (Private c j k .dispatch → r.moment.key.isSome = z.moment.key.isSome →
    r.moment.key = z.moment.key) ∧
  (Private c j k .review → r.moment.fixed = z.moment.fixed →
    (r.moment.fixed = 2 → r.moment.queries.length = z.moment.queries.length) →
    r.moment.key = z.moment.key ∧ r.moment.queries = z.moment.queries ∧
    r.moment.answer = z.moment.answer ∧ r.charge = z.charge) ∧
  (Private c j k .client → r.moment.answer.isSome = z.moment.answer.isSome →
    r.moment.answer = z.moment.answer)

theorem seen_key {x : Trace n} {b : Moment n} (f : Follows x m p b) :
    b.key = if b.key.isSome then some x.handle else Option.none := by cases f <;> rfl

theorem seen_reply {x : Trace n} {b : Moment n} (f : Follows x m p b) :
    b.answer = if b.answer.isSome then some x.answer else Option.none := by cases f <;> rfl

theorem seen_review {x : Trace n} {b : Moment n} (f : Follows x m p b) :
    b.key = (if b.fixed = 0 then Option.none else some x.handle) ∧
    b.queries = (if b.fixed = 3 then x.probes else
      if b.fixed = 2 then x.probes.take b.queries.length else []) ∧
    b.answer = (if b.fixed = 3 then some x.answer else Option.none) := by
  cases f with
  | start | issued | custody | exit => exact ⟨rfl,rfl,rfl⟩
  | reads k => exact ⟨rfl,((initial_iff _ _).mp k).symm,rfl⟩

theorem paid_log (h : Admitted c t) (a : Audit.Batch n) (g : Private c j k .review) :
    (choose a c t j).handle = (choose a c t k).handle ∧
    (choose a c t j).probes = (choose a c t k).probes ∧
    (choose a c t j).answer = (choose a c t k).answer := by
  obtain ⟨f,_,u⟩ := (admitted _ _).mpr h
  obtain ⟨d,w,e⟩ := u j.input k.input .review g
  have b : Audit.bit j.input = Audit.bit k.input := by
    funext i
    rcases e with l|l
    · simp [Audit.bit,← w,l]
    · simp [Audit.bit,l,w]
  unfold choose
  rw [erased a h,erased a h]
  have same := (Audit.handle_eq f _ _).mpr d
  simp only [publicRun,trace,normalize,Audit.tape,Audit.check,b,same,w,d,and_self]

theorem assigned (h : Admitted c t) (v : Path a c t j r) (u : Path a c t k z) :
    Selects c j r k z := by
  obtain ⟨f,_,w⟩ := (admitted _ _).mpr h
  refine ⟨?_,?_,?_⟩
  · intro g l
    have same : (choose a c t j).handle = (choose a c t k).handle :=
      (Audit.handle_eq f _ _).mpr (w _ _ .dispatch g)
    exact (seen_key v.1).trans (by rw [l,same];exact (seen_key u.1).symm)
  · intro g phase len
    obtain ⟨p,q,y⟩ := paid_log h a g
    obtain ⟨b,d,e⟩ := seen_review v.1
    obtain ⟨b',d',e'⟩ := seen_review u.1
    have key : r.moment.key = z.moment.key := b.trans (by rw [phase,p];exact b'.symm)
    have verdict : r.moment.answer = z.moment.answer := e.trans (by rw [phase,y];exact e'.symm)
    have same : r.moment.queries = z.moment.queries := by
      by_cases x : r.moment.fixed = 2
      · exact d.trans (by rw [q,len x,phase];exact d'.symm)
      · rw [← phase] at d'
        exact d.trans (by rw [q,ite_eq_right x];rw [ite_eq_right x] at d';exact d'.symm)
    refine ⟨key,same,verdict,?_⟩
    have a1 : r.charge = r.moment.meter c.price := congrArg Entry.charge v.2
    have a2 : z.charge = z.moment.meter c.price := congrArg Entry.charge u.2
    rw [a1,a2,Moment.meter,Moment.meter,phase,same]
  · intro g l
    have same : (choose a c t j).answer = (choose a c t k).answer := by
      rw [(chosen h _ _).1,(chosen h _ _).1]
      exact w _ _ .client g
    exact (seen_reply v.1).trans (by rw [l,same];exact (seen_reply u.1).symm)

end Catena.Custody
