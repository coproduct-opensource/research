import ControlFront

/-! Wire the four decisions to the two authorized actions.
    The path judge accepts no empty claim on an open route. -/
namespace Catena.Federation

inductive Action where
  | share | copy
  deriving Repr, DecidableEq

def route : Branch → Flow Gate
  | .cluster => .series (.edge .scope) (.series (.edge .cloudMember)
      (.series (.edge .clusterMember) (.series (.edge .kApproval) (.edge .central))))
  | .app => .series (.edge .scope) (.series (.edge .appRole)
      (.series (.edge .currentApproval) (.edge .central)))
  | .header => .series (.edge .proxyRole) (.series (.edge .consumerRole)
      (.series (.edge .proxyScope) (.series (.edge .appScope)
      (.series (.edge .currentApproval) (.edge .central)))))
  | .standing => .edge .exception

def action : Action → Flow Gate
  | .share => route .cluster
  | .copy => .parallel (route .app) (.parallel (route .header) (route .standing))

def paths : Action → List Branch
  | .share => [.cluster]
  | .copy => [.app,.header,.standing]

theorem paths_eq (u : Action) : (action u).routes = (paths u).map gates := by
  cases u <;> rfl

theorem route_eq (b : Branch) : (route b).routes = [gates b] := by cases b <;> rfl

def effective (s : Settings) (r : Row) (u : Action) :=
  (paths u).any (grants s r)

theorem effective_iff (s : Settings) (r : Row) (u : Action) :
    effective s r u = true ↔ (action u).Allows (openAt s r) := by
  rw [closure,paths_eq,effective,List.any_eq_true]
  constructor
  · rintro ⟨b,m,e⟩
    exact ⟨gates b,List.mem_map.mpr ⟨b,m,rfl⟩,List.all_eq_true.mp e⟩
  · rintro ⟨p,k,t⟩
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp k
    exact ⟨b,m,List.all_eq_true.mpr t⟩

theorem effective_evidence {s : Settings} {r : Row} {u : Action} {c : Evidence Gate}
    (h : check (action u) (openAt s r) c = true) : c.yes = effective s r u :=
  Bool.eq_iff_iff.mpr ((reliable h).trans (effective_iff _ _ _).symm)

def requested (r : Row) : Action → Bool
  | .share => due r
  | .copy => due r || localGrant r

theorem action_law {s : Settings} {r : Row} (x : Exact s) (h : Falling r)
    (u : Action) : effective s r u = requested r u := by
  cases u <;> simp [effective,paths,x r h,requested,reference]

/-- The first stopped edge by one-based position, or zero for
    success. A producer may give a different valid cut. -/
def failure {X : Type} (v : X → Bool) : List X → Nat
  | [] => 0
  | e :: es => if v e then
      match failure v es with
      | 0 => 0
      | n+1 => n+2
    else 1

def gateAt : List Gate → Nat → Option Gate
  | [],_ => none
  | e :: _,0 => some e
  | _ :: es,i+1 => gateAt es i

theorem at_gate {es : List Gate} {i : Nat} {e : Gate} (t : gateAt es i = some e) :
    e ∈ es := by
  induction es generalizing i with
  | nil => contradiction
  | cons a es ih =>
    cases i with
    | zero =>
      have f : a = e := Option.some.inj t
      exact f ▸ List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem a (ih (i:=i) t)

def edgeCheck (v : Gate → Bool) (es : List Gate) : Nat → Bool
  | 0 => es.all v
  | i+1 => match gateAt es i with
    | some e => !(v e)
    | none => false

theorem explained (v : Gate → Bool) (es : List Gate) :
    edgeCheck v es (failure v es) = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases w : v e with
    | false => simp [failure,edgeCheck,gateAt,w]
    | true =>
      simp only [failure,w,ite_true]
      cases q : failure v es with
      | zero => rw [q] at ih; simpa [edgeCheck,w] using ih
      | succ n =>
        rw [q] at ih
        exact ih

theorem explanation_sound {v : Gate → Bool} {es : List Gate} {i : Nat}
    (k : edgeCheck v es i = true) : (i = 0 ↔ es.all v = true) := by
  cases i with
  | zero => exact ⟨fun _ => k,fun _ => rfl⟩
  | succ i =>
    refine ⟨fun h => False.elim (Nat.noConfusion h),?_⟩
    intro e
    unfold edgeCheck at k
    cases t : gateAt es i with
    | none => simp [t] at k
    | some a =>
      have y := List.all_eq_true.mp e a (at_gate t)
      simp [t,y] at k

end Catena.Federation
