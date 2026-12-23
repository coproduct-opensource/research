import ScopeReaders

/-! Tests on pairs quantify over the original joint support.
    A graph of potential violations retains the two jobs together
    through the change of representation. It never reconstructs the
    support as a product of two marginal projections. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

variable {k : Job n} {z : Entry n}

def Respect (j : Job n) (r : Entry n) :=
  (∀ i, i < 6 ∨ 15 ≤ i → r.post i = j.mem i) ∧
  ∀ e ∈ r.moment.events, touches e → Honors j.mem j.req r.moment.route e

def Conceals (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) (k : Job n) (z : Entry n) :=
  Selects c j r k z ∧
  (shared j.mem = shared k.mem →
    tellOriginal (consent a t j) j r = tellOriginal (consent a t k) k z →
    shared (released j r) = shared (released k z)) ∧
  (separate j.mem = separate k.mem →
    tellCopy (consent a t j) j r = tellCopy (consent a t k) k z →
    separate (released j r) = separate (released k z))

theorem respects (v : Path a c t j r) : Respect j r := by
  have k := confined (along _ _ _ v.1).2.1
  exact ⟨fun i l => by rw [← (ordered v).2];exact k.1 i l,k.2.1⟩

theorem paired (h : Admitted c t) (v : Path a c t j r) (u : Path a c t k z) :
    Conceals a c t j r k z := by
  refine ⟨assigned h v u,fun b d => ?_,fun b d => ?_⟩
  · rw [(disclosure h v).1,(disclosure h u).1,b,d]
  · rw [(disclosure h v).2,(disclosure h u).2,b,d]

def clock (x : Moment n) := (x.fixed,if x.fixed = 2 then x.queries.length else 0)
def review (r : Entry n) := (r.moment.key,r.moment.queries,r.moment.answer,r.charge)

/-- These observations may be classified with an arbitrary, even
    nontransitive private-pair request. No equivalence closure is used. -/
inductive Difference (c : Audit.Terms n) (s : Signature n)
    (j : Job n) (r : Entry n) (k : Job n) (z : Entry n) : Prop where
  | dispatch (g : c.privatePair j.input k.input .dispatch = true)
      (e : r.moment.key.isSome = z.moment.key.isSome)
      (d : r.moment.key ≠ z.moment.key)
  | reviewLog (g : c.privatePair j.input k.input .review = true)
      (e : clock r.moment = clock z.moment)
      (d : review r ≠ review z)
  | client (g : c.privatePair j.input k.input .client = true)
      (e : r.moment.answer.isSome = z.moment.answer.isSome)
      (d : r.moment.answer ≠ z.moment.answer)
  | original
      (e : (shared j.mem,tellOriginal (perform (rightsOf s j)) j r) =
           (shared k.mem,tellOriginal (perform (rightsOf s k)) k z))
      (d : shared (released j r) ≠ shared (released k z))
  | privateCopy
      (e : (separate j.mem,tellCopy (perform (rightsOf s j)) j r) =
           (separate k.mem,tellCopy (perform (rightsOf s k)) k z))
      (d : separate (released j r) ≠ separate (released k z))

theorem clock_eq (x y : Moment n) :
    clock x = clock y ↔
    x.fixed = y.fixed ∧ (x.fixed = 2 → x.queries.length = y.queries.length) := by
  constructor
  · intro e
    have p : x.fixed = y.fixed := congrArg Prod.fst e
    refine ⟨p,fun g => ?_⟩
    have f := congrArg Prod.snd e
    simpa only [clock,← p,g,ite_true] using f
  · rintro ⟨p,h⟩
    unfold clock
    rw [← p]
    by_cases b : x.fixed = 2
    · rw [h b]
    · rw [ite_eq_right b,ite_eq_right b]

theorem small_eq {f g : Payload} (e : ¬ f ≠ g) : f = g := by
  funext i
  by_cases l : f i = g i
  · exact l
  · exact (e (fun v => l (congrFun v i))).elim

theorem private_iff (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j k : Job n) (r z : Entry n) :
    Conceals a c t j r k z ↔ ¬ Difference c (normalize t) j r k z := by
  rw [Conceals,consent_eq,consent_eq]
  constructor
  · rintro ⟨⟨u,v,w⟩,l,f⟩ d
    cases d with
    | dispatch g e d => exact d (u g e)
    | client g e d => exact d (w g e)
    | reviewLog g e d =>
      obtain ⟨a,b,c,x⟩ := v g ((clock_eq _ _).mp e).1 ((clock_eq _ _).mp e).2
      exact d (Prod.ext a (Prod.ext b (Prod.ext c x)))
    | original e d => exact d (l (congrArg Prod.fst e) (congrArg Prod.snd e))
    | privateCopy e d => exact d (f (congrArg Prod.fst e) (congrArg Prod.snd e))
  · intro h
    refine ⟨⟨fun g l => Decidable.byContradiction fun d => h (.dispatch g l d),?_,
      fun g l => Decidable.byContradiction fun d => h (.client g l d)⟩,
      fun b l => small_eq fun d => h (.original (Prod.ext b l) d),
      fun b l => small_eq fun d => h (.privateCopy (Prod.ext b l) d)⟩
    intro g u v
    have e : review r = review z := Decidable.byContradiction fun d =>
      h (.reviewLog g ((clock_eq _ _).mpr ⟨u,v⟩) d)
    simpa only [review,Prod.mk.injEq] using e

end Catena.Custody
