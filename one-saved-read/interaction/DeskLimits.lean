import RouteChecks

/-! A tree can lose a required distinction. A cycle can
    preserve every local answer. A current signal at the wrong
    boundary need not repair the meaning of an upstream copy. -/
namespace Catena.Federation

def grades := [Group.absent,.reader,.writer]
def roles := [Role.none,.browse,.edit]

theorem cloud_translation (g : Group) :
    clusterMeaning.receive (clusterMeaning.send (cloudMeaning.send g)) = writer g :=
  coherent_path (f:=cloudMeaning) (g:=clusterMeaning)
    (fun x => by cases x <;> rfl) (fun _ => rfl) rfl g

theorem first_mismatch :
    compare cloudMeaning grades = none ∧ compare clusterMeaning roles = none ∧
    compare appMeaning grades = none ∧ compare (proxyMeaning false) grades = some .reader ∧
    compare (proxyMeaning true) grades = none ∧ compare headerMeaning [false,true] = none := by
  decide

def cloudChain (r : Row) :=
  (localScope r,cached r false 2,cached r false 5,approvalNow r,r.tick)

theorem tree_failure : cloudChain ada = cloudChain gus ∧ due ada ≠ due gus ∧
    ¬Nonempty (Decision cloudChain due) :=
  ⟨rfl,Bool.noConfusion,fun d =>
    Bool.noConfusion ((local_limit _ _).mp d ada gus rfl)⟩

def chainView (s : Settings) (r : Row) :=
  (localScope r,writer (cached r s.cloud 2),writer (cached r s.cluster 5),approvalNow r,
    openAt s r .central,r.tick)

abbrev FallingRow := {r : Row // Falling r}

theorem chain_threshold (s : Settings) :
    Nonempty (Decision (fun r : FallingRow => chainView s r) (fun r => due r)) ↔
      s.cloud = true ∨ s.cluster = true ∨ s.joint = true := by
  have d := local_limit (fun r : FallingRow => chainView s r) (fun r => due r)
  constructor
  · intro h
    cases c : s.cloud with
    | true => exact Or.inl rfl
    | false =>
      cases k : s.cluster with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        cases j : s.joint with
        | true => exact Or.inr (Or.inr rfl)
        | false =>
          have e : chainView s ada = chainView s gus := by
            simp only [chainView,openAt,c,k,j,Bool.not_false,Bool.true_or]
            rfl
          exact False.elim (Bool.noConfusion (d.mp h
            ⟨ada,fun t => Group.noConfusion t⟩ ⟨gus,fun _ => rfl⟩ e))
  · intro w
    apply d.mpr
    intro x y e
    change chainView s x.val = chainView s y.val at e
    change due x.val = due y.val
    simp only [chainView,Prod.mk.injEq] at e
    obtain ⟨a,b,c,q,j,_⟩ := e
    unfold due
    rw [a,q]
    rcases w with h|h|h
    · rw [h,fresh,fresh] at b
      rw [b]
    · rw [h,fresh,fresh] at c
      rw [c]
    · simp only [openAt,h,Bool.not_true,Bool.false_or,a] at j
      rw [Bool.and_comm (localScope _),j,Bool.and_comm (writer _)]

theorem upstream_gap :
    Exact (jointDesk false) ∧ ¬Consistent (jointDesk false) :=
  ⟨install rfl,fun h => Bool.noConfusion ((meaning _).mp h)⟩

theorem activation_breaks :
    ∃ r, ¬Falling r ∧ due r = true ∧ grants (jointDesk true) r .cluster = false :=
  ⟨t3 .absent .writer true true true,fun h => Group.noConfusion (h rfl),rfl,rfl⟩

def eli := t3 .writer .absent false true true

theorem mixed :
    (∀ t, due {eli with tick := t} = false) ∧
    (∀ b, b ≠ .standing → grants base {eli with tick := 4} b = true) := by
  constructor
  · intro t
    simp only [due,groupNow,approvalNow,eli,t3]
    split <;> rfl
  · intro b k
    cases b <;> first | rfl | contradiction

def footprint (s : Settings) (r : Row) :=
  [false,true].filter fun target => grants s {r with target} .header

theorem audiences :
    footprint base cy = [false,true] ∧
    footprint {base with upstream := true} cy = [false] ∧
    footprint {base with downstream := true} cy = [false] := by decide

end Catena.Federation
