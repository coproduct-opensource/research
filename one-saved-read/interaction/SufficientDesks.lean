import RequiredDesks

/-! Apply the rule to arbitrary tick values, either home, both
    approval transitions and every group history without a new writer. -/
namespace Catena.Federation

variable {s : Settings} {r : Row}

theorem fresh (r : Row) (n : Nat) : cached r true n = groupNow r := by
  simp [cached,groupNow]

theorem kept (m : Falling r) (w : writer (groupNow r) = true) (a : Bool) (d : Nat) :
    cached r a d = .writer := by
  have e : groupNow r = .writer := of_decide_eq_true w
  unfold groupNow at e
  cases a
  case true => exact (fresh r d).trans (by simpa [groupNow] using e)
  unfold cached
  simp only [Bool.false_eq_true,ite_false]
  split
  · split at e
    · exact e
    · exact m e
  · split at e
    · rename_i h k
      exact False.elim (h (Nat.lt_of_lt_of_le k (Nat.le_add_right _ _)))
    · exact e

theorem endorse_now (q : s.approval = true) (r : Row) :
    endorse r s.approval = approvalNow r := by simp [q,endorse,approvalNow]

theorem all_pass (m : Falling r) (q : s.approval = true)
    (k : due r = true) (b : Branch) (n : b ≠ .standing) : grants s r b = true := by
  simp [due] at k
  obtain ⟨⟨h,w⟩,a⟩ := k
  have central : openAt s r .central = true := by
    simp [openAt,h,w]
  have ok (e : Gate) (d : e ≠ .exception) : openAt s r e = true := by
    have v : writer (groupNow r) = true := w
    cases e with
    | central => exact central
    | exception => contradiction
    | kApproval => exact (endorse_now q r).trans a
    | proxyRole =>
      change (proxyMeaning _).send _ = true
      rw [kept m v]
      cases s.translate <;> rfl
    | _ => simp [openAt,kept m v,writer,h,a]
  apply List.all_eq_true.mpr
  intro e j
  exact ok e (by intro eq; subst e; cases b <;> simp [gates] at j n)

theorem gated (e : blueprint s = true) (b : Branch) (n : b ≠ .standing)
    (a : grants s r b = true) : due r = true := by
  have q := (Bool.and_eq_true_iff.mp e).1
  have c := (Bool.and_eq_true_iff.mp e).2
  have each := List.all_eq_true.mp a
  have approval : approvalNow r = true := by
    cases b
    · exact (endorse_now q r).symm.trans (each .kApproval (by decide))
    · exact each .currentApproval (by decide)
    · exact each .currentApproval (by decide)
    · contradiction
  have use (h : localScope r = true) (w : writer (groupNow r) = true) :
      due r = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,w⟩,approval⟩
  rcases Bool.or_eq_true_iff.mp c with j|p
  · have z : openAt s r .central = true :=
      each .central (by cases b <;> first | decide | contradiction)
    simp only [openAt,j,Bool.not_true,Bool.false_or,Bool.and_eq_true] at z
    exact use z.2 z.1
  simp only [Bool.and_eq_true,Bool.or_eq_true] at p
  obtain ⟨⟨⟨⟨app,h⟩,k⟩,d⟩,u⟩ := p
  cases b with
  | cluster =>
    apply use (each .scope (by decide))
    rcases k with c|c
    · have g := each .cloudMember (by decide)
      simpa only [openAt,c,fresh] using g
    · have g := each .clusterMember (by decide)
      simpa only [openAt,c,fresh] using g
  | app =>
    apply use (each .scope (by decide))
    simpa only [openAt,app,fresh] using each .appRole (by decide)
  | header =>
    apply use
    · rcases u with x|x
      · simpa [openAt,x] using each .proxyScope (by decide)
      · simpa [openAt,x] using each .appScope (by decide)
    · rcases d with x|x
      · simpa [openAt,proxyMeaning,x,h,fresh] using each .proxyRole (by decide)
      · simpa [openAt,x,h,fresh] using each .consumerRole (by decide)
  | standing => contradiction

theorem install (h : blueprint s = true) : Exact s := by
  intro r m b
  by_cases e : b = .standing
  · subst b
    simp [grants,gates,openAt,reference]
  have w : reference r b = due r := by cases b <;> first | rfl | contradiction
  rw [w]
  exact Bool.eq_iff_iff.mpr ⟨gated h b e,fun k => all_pass m (Bool.and_eq_true_iff.mp h).1 k b e⟩

theorem synthesis (s : Settings) :
    (Exact s ↔ blueprint s = true) ∧ (Exact s ↔ Basis s) := by
  have n := fun h => (critical s).mp (challenges h)
  exact ⟨⟨n,install⟩,challenges,fun e => install ((critical s).mp e)⟩

end Catena.Federation
