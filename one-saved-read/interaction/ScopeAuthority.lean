import ScopeDebit

/-! Compare the operational authorization rule, phrased in terms of
    issued reads and owner and source decisions, with containment in
    the probe and action relations. No well-formed trace is assumed. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def Authorized (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) :=
  (∀ i b, (i,b) ∈ r.moment.queries → c.grant j.input i = true) ∧
  (r.moment.route ≠ .refuse → Mandate a t j r.moment.route) ∧
  (r.moment.events ≠ [] → Mandate a t j r.moment.route)

def scopes (c : Audit.Terms n) (w : Audit.Input n) :=
  (List.finRange n).filter (c.grant w)

def ActionSet (x : Moment n) (q : Route) :=
  (x.route = q ∧ q ≠ .refuse) ∨ (∃ e ∈ x.events, x.route = q)

def Contained (c : Audit.Terms n) (s : Signature n) (j : Job n) (r : Entry n) :=
  r.moment.queries.map Prod.fst ⊆ scopes c j.input ∧
  ∀ q, ActionSet r.moment q → perform (rightsOf s j) q = true

theorem domain (c : Audit.Terms n) (w : Audit.Input n) (ys : Probes n) :
    (∀ i b, (i,b) ∈ ys → c.grant w i = true) ↔
    ys.map Prod.fst ⊆ scopes c w := by
  constructor
  · intro h i m
    obtain ⟨⟨j,b⟩,k,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨List.mem_finRange _,h _ _ k⟩
  · intro h i b m
    exact (List.mem_filter.mp (h (List.mem_map.mpr ⟨_,m,rfl⟩))).2

theorem authority_iff (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n)
    (j : Job n) (r : Entry n) :
    Authorized a c t j r ↔ Contained c (normalize t) j r := by
  rw [Authorized,domain,Contained]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨sel,write⟩ q (⟨rfl,k⟩|⟨e,k,rfl⟩)
    · exact (justified _ _ _ _).mpr (sel k)
    · exact (justified _ _ _ _).mpr (write (fun f => List.not_mem_nil (f ▸ k)))
  · intro h
    constructor
    · exact fun k => (justified _ _ _ _).mp (h _ (.inl ⟨rfl,k⟩))
    · intro e
      obtain ⟨b,f⟩ := List.exists_mem_of_ne_nil _ e
      exact (justified _ _ _ _).mp (h _ (.inr ⟨b,f,rfl⟩))

theorem paid (h : Admitted c t) (a : Audit.Batch n) (j : Job n) :
    Audit.Covers c j.input ((choose a c t j).probes.map Prod.fst) := by
  unfold choose
  rw [erased a h]
  simpa [publicRun,trace,normalize,Function.comp_def] using (Audit.Geometry.execute a h j.input).2.2.1

theorem authorize (h : Admitted c t) (v : Path a c t j r) :
    Authorized a c t j r := by
  obtain ⟨e,p,f,_⟩ := along _ _ _ v.1
  refine ⟨fun i b u => (paid h a j).2 _ (List.mem_map.mpr ⟨_,e.subset u,rfl⟩),?_⟩
  have x : r.moment.route ≠ .refuse → Mandate a t j r.moment.route := by
    intro k
    have l := f.resolve_right k
    rw [l] at k ⊢
    exact route_allowed h _ k
  exact ⟨x,fun g => x (began p g).1.1⟩

end Catena.Custody
