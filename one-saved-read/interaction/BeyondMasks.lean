import WithdrawalTime

/-! The six tests constrain arbitrary local algorithms, even
    ones that ignore failed gates or compute something other than
    conjunction. A desk sees a tick and its entire vector of replies. -/
namespace Catena.Federation

def incoming (s : Settings) (b : Branch) (r : FallingRow) :=
  (r.val.tick,(gates b).map (openAt s r.val))

def law (b : Branch) (r : FallingRow) := reference r.val b

def Possible (s : Settings) :=
  ∀ b, Nonempty (Decision (incoming s b) (law b))

def allGreen (s : Settings) (b : Branch) : Decision (incoming s b) (law b) → Prop :=
  fun o => ∀ r, o.may (incoming s b r) (grants s r.val b)

theorem serve {s : Settings} (h : Exact s) (b : Branch) :
    ∃ o : Decision (incoming s b) (law b), allGreen s b o := by
  let o : Decision (incoming s b) (law b) :=
    { may := fun v a => v.2.all id = a
      returns := fun _ => ⟨_,rfl⟩
      correct := by
        intro r a e
        change ((gates b).map (openAt s r.val)).all id = a at e
        apply Eq.trans (h r.val r.property b).symm
        simpa [grants,List.all_map] using e }
  exact ⟨o,fun r => by
    change ((gates b).map (openAt s r.val)).all id = grants s r.val b
    simp [List.all_map,grants]⟩

def unconfirmed := t3 .writer .writer false false true

theorem same_tick {s : Settings} (q : s.approval = false) :
    incoming s .cluster ⟨hui,fun _ => rfl⟩ =
      incoming s .cluster ⟨unconfirmed,fun _ => rfl⟩ := by
  simp only [incoming,gates,List.map_cons,List.map_nil,openAt,q]
  rfl

theorem needs_approval {s : Settings} (h : Possible s) : s.approval = true := by
  cases k : s.approval with
  | true => rfl
  | false =>
    have d := (local_limit _ _).mp (h .cluster)
    exact False.elim (Bool.noConfusion
      (d ⟨hui,fun _ => rfl⟩ ⟨unconfirmed,fun _ => rfl⟩ (same_tick k)))

theorem equal_green {s : Settings} {r t : FallingRow} {b : Branch}
    (e : r.val.tick = t.val.tick)
    (a : grants s r.val b = true) (c : grants s t.val b = true) :
    incoming s b r = incoming s b t :=
  Prod.ext e (List.map_congr_left fun i m =>
    (List.all_eq_true.mp a i m).trans (List.all_eq_true.mp c i m).symm)

theorem must_stop {s : Settings} (h : Possible s) {r : Row} (m : Falling r)
    (t : r.tick = 3) (k : due r = false)
    (b : Branch) (u : b ≠ .standing) : grants s r b = false := by
  cases e : grants s r b with
  | false => rfl
  | true =>
    have c := all_pass (r:=gus) (fun _ => rfl) (needs_approval h) rfl b u
    have w := (local_limit _ _).mp (h b) ⟨r,m⟩ ⟨gus,fun _ => rfl⟩ (equal_green t e c)
    have p (z : FallingRow) : law b z = due z.val := by cases b <;> first | rfl | contradiction
    rw [p,p] at w
    exact False.elim (Bool.noConfusion (k.symm.trans w))

theorem algorithm_limit (s : Settings) :
    Possible s ↔ blueprint s = true := by
  constructor
  · intro h
    apply (critical s).mp
    have k := must_stop h (r:=ada) (fun e => Group.noConfusion e) rfl rfl
    exact ⟨(cluster_age s).trans (needs_approval h),
      k .cluster (by decide),k .app (by decide),k .header (by decide),
      must_stop h (r:=ben) (fun e => Group.noConfusion e) rfl rfl .header (by decide),
      must_stop h (r:=cy) (fun _ => rfl) rfl rfl .header (by decide)⟩
  · intro b i
    obtain ⟨o,_⟩ := serve (install b) i
    exact ⟨o⟩

theorem algorithm_front (truth : Bool) (s : Settings) :
    s ∈ menus truth ↔
      (Possible s ∧ (truth = true → Consistent s)) ∧
      ∀ r, Possible r → (truth = true → Consistent r) → included r s = true → r = s := by
  rw [frontier]
  have eq (r : Settings) : Exact r ↔ Possible r :=
    (synthesis r).1.trans (algorithm_limit r).symm
  simp only [Works,eq,and_imp]

end Catena.Federation
