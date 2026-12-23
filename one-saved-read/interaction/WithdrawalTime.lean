import DeskLimits

/-! All dependent rows of Ada and Dee can simultaneously
    last to their upper bounds. An independent issuer can keep
    the copy action alive after every other path is gone. -/
namespace Catena.Federation

def lost (keep home : Bool) (t : Nat) : Row :=
  {ada with tick := t, target := home, exception := keep}

def expiry (keep home : Bool) : Gate → End
  | .scope => if home then .forever else .atTick 0
  | .cloudMember => .atTick 5
  | .clusterMember => .atTick 8
  | .appRole => .atTick 9
  | .proxyRole => .atTick 6
  | .exception => if keep && home then .forever else .atTick 0
  | .kApproval | .currentApproval | .consumerRole | .proxyScope | .appScope |
    .central => .forever

theorem reaches (keep home : Bool) (t : Nat) :
    openAt base (lost keep home t) = fun i => (expiry keep home i).alive t := by
  funext i
  cases i <;> simp [openAt,base,expiry,End.alive,cached,lost,ada,t3,proxyMeaning,
    endorse,approvalNow,localGrant,localScope,writer,member]
  case currentApproval => exact ite_self _
  all_goals try split <;> simp_all
  all_goals cases keep <;> cases home <;> simp

theorem endings (keep home : Bool) (t : Nat) (u : Action) :
    effective base (lost keep home t) u = (revoke (action u) (expiry keep home)).alive t := by
  apply Bool.eq_iff_iff.mpr
  rw [effective_iff,reaches,max_min]

theorem deadlines :
    revoke (route .cluster) (expiry false true) = .atTick 5 ∧
    revoke (route .app) (expiry false true) = .atTick 9 ∧
    revoke (route .header) (expiry false true) = .atTick 6 ∧
    revoke (action .copy) (expiry false true) = .atTick 9 ∧
    revoke (action .copy) (expiry false false) = .atTick 6 ∧
    revoke (action .copy) (expiry true true) = .forever := by decide

theorem standing (t : Nat) : effective base (lost true true t) .copy = true := by
  rw [endings]
  exact rfl

theorem last_copy (t : Nat) :
    effective base (lost false true t) .copy = true ↔ t < 9 := by
  rw [endings,deadlines.2.2.2.1,End.alive,decide_eq_true_eq]

theorem replacement :
    grants base (lost false true 5) .cluster = false ∧
    grants base (lost false true 6) .header = false ∧
    grants base (lost false true 8) .app = true ∧
    effective base (lost false true 9) .copy = false := by decide

end Catena.Federation
