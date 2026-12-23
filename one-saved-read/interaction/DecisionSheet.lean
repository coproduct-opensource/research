import BeyondMasks

/-! The row order, bit order and witness encoding for the
    preregistered comparison. Each route has its own refusal reason. -/
namespace Catena.Federation

def pairs : List (Group × Group) :=
  [(.absent,.absent),(.reader,.absent),(.reader,.reader),
   (.writer,.absent),(.writer,.reader),(.writer,.writer)]

def both := [false,true]

def rows : List Row :=
  pairs.flatMap fun (old,new) => both.flatMap fun p => both.flatMap fun q =>
    both.flatMap fun h => both.flatMap fun t => both.flatMap fun d =>
      (List.range 10).map fun i => ⟨old,new,p,q,h,t,d,i⟩

def switch (n k : Nat) := decide (n / (2^k) % 2 = 1)

def settings (n : Nat) : Settings :=
  ⟨switch n 0,switch n 1,switch n 2,switch n 3,switch n 4,switch n 5,switch n 6,
   switch n 7,switch n 8,switch n 9⟩

def bit (b : Bool) : Nat := if b then 1 else 0

def mask (f : Branch → Bool) : UInt8 :=
  (bit (f .cluster) + 2 * bit (f .app) + 4 * bit (f .header) +
     8 * bit (f .standing)).toUInt8

theorem mask_exact (f g : Branch → Bool) : mask f = mask g ↔ ∀ b, f b = g b := by
  let decode (n : UInt8) (b : Branch) := switch n.toNat (match b with
    | .cluster => 0 | .app => 1 | .header => 2 | .standing => 3)
  have read (k : Branch → Bool) (b : Branch) : decode (mask k) b = k b := by
    cases b <;> unfold mask <;> cases k .cluster <;> cases k .app <;>
      cases k .header <;> cases k .standing <;> rfl
  exact ⟨fun h b => (read f b).symm.trans
    ((congrArg (fun i => decode i b) h).trans (read g b)),fun h => congrArg mask (funext h)⟩

def coarseEdge (r : Row) : Gate → Bool
  | .cloudMember => member (cached r false 2)
  | .clusterMember => member (cached r false 5)
  | .kApproval => endorse r false
  | .appRole => member (cached r false 6)
  | .currentApproval => approvalNow r
  | .proxyRole => member (cached r false 3)
  | .exception => localGrant r
  | .scope | .consumerRole | .proxyScope | .appScope | .central => true

def reach (r : Row) (b : Branch) := (gates b).all (coarseEdge r)

def mistakes (s : Settings) : List Bool :=
  grades.map (fun g => decide (cloudMeaning.receive (cloudMeaning.send g) ≠ cloudMeaning.source g)) ++
  roles.map (fun c => decide (clusterMeaning.receive (clusterMeaning.send c) ≠ clusterMeaning.source c)) ++
  grades.map (fun g => decide (appMeaning.receive (appMeaning.send g) ≠ appMeaning.source g)) ++
  grades.map (fun g => decide ((proxyMeaning s.translate).receive ((proxyMeaning s.translate).send g)
    ≠ (proxyMeaning s.translate).source g)) ++
  both.map (fun b => decide (headerMeaning.receive (headerMeaning.send b) ≠ headerMeaning.source b))

theorem mistake_criterion (s : Settings) :
    (mistakes s).any id = false ↔ Consistent s := by
  rw [meaning]
  unfold mistakes
  cases s.translate <;> decide

def status (s : Settings) (r : Row) (b : Branch) :=
  failure (openAt s r) (gates b)

theorem stop_bound (v : Gate → Bool) (es : List Gate) :
    failure v es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons y es h =>
    rw [failure,List.length_cons]
    split
    · cases e : failure v es
      · exact Nat.zero_le _
      · rw [e] at h
        exact Nat.succ_le_succ h
    · exact Nat.succ_le_succ (Nat.zero_le _)

theorem stop_byte (s : Settings) (r : Row) (b : Branch) :
    (status s r b).toUInt8.toNat = status s r b := by
  have bound : (gates b).length < 256 := by cases b <;> decide
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (stop_bound _ _) bound)

theorem row_law (s : Settings) (r : Row) (b : Branch) :
    edgeCheck (openAt s r) (gates b) (status s r b).toUInt8.toNat = true ∧
    ((status s r b).toUInt8.toNat = 0 ↔ (route b).Allows (openAt s r)) := by
  rw [stop_byte,closure,route_eq]
  have k := explained (openAt s r) (gates b)
  refine ⟨k,?_⟩
  simp only [List.mem_singleton,exists_eq_left]
  exact (explanation_sound k).trans List.all_eq_true

end Catena.Federation
