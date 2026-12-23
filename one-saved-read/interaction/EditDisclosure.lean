import EditPost

/-! Describe each allowed release separately. The original observer receives at most the approved patch. The other observer receives the private result only on a completed copy. Neither needs the audit slots or the two readings of permission. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}
open Access
variable {xs ys : List Access}

abbrev Patch := Nat × Word
abbrev Payload := Fin 2 → Word
abbrev Copy := Patch × (Fin 2 → Option Word)

def patch (p : Request) : Patch := (p.index.toNat,p.value)

def visible (m : Memory) (i : Fin 2) : Option Word :=
  if i.val < (extent m).toNat then some (shared m i) else none

def originalRelease (m : Memory) (p : Request) (q : Route) :=
  if (applyRequest m p q).answer = 1 then some (patch p) else none

def privateRelease (m : Memory) (p : Request) (q : Route) : Option Copy :=
  if (applyRequest m p q).answer = 2 then some (patch p,visible m) else none

def originalView (before : Payload) : Option Patch → Payload
  | none => before
  | some (idx,w) => fun i => if i.val = idx then w else before i

def privateView (before : Payload) : Option Copy → Payload
  | none => before
  | some ((idx,w),f) => fun i =>
    match f i with
    | none => before i
    | some v => if i.val = idx then w else v

theorem visible_iff : (applyRequest m p q).answer = 1 ↔ q = .share ∧ Permitted m p q := by
  constructor
  · intro h
    have ok := (answer_iff (p:=p) (m:=m) (q:=q)).mp (by rw [h];decide)
    rw [accepted ok] at h
    exact ⟨(parses q).symm.trans (congrArg parse h),ok⟩
  · rintro ⟨rfl,ok⟩
    rw [accepted ok]
    rfl

theorem private_iff : (applyRequest m p q).answer = 2 ↔ q = .copy ∧ Permitted m p q := by
  constructor
  · intro h
    have ok := (answer_iff (p:=p) (m:=m) (q:=q)).mp (by rw [h];decide)
    rw [accepted ok] at h
    exact ⟨(parses q).symm.trans (congrArg parse h),ok⟩
  · rintro ⟨rfl,ok⟩
    rw [accepted ok]
    rfl

theorem release (m : Memory) (p : Request) (q : Route) :
    shared (after m p q) = originalView (shared m) (originalRelease m p q) ∧
    separate (after m p q) = privateView (separate m) (privateRelease m p q) := by
  unfold originalRelease privateRelease
  cases test : perform (offer m p) q with
  | false =>
    have lost : ¬ Permitted m p q := by
      intro e; exact Bool.noConfusion (test.symm.trans (offer_iff.mpr e))
    rw [denied_memory lost,refused lost]
    exact ⟨rfl,rfl⟩
  | true =>
    have ok := offer_iff.mp test
    obtain ⟨l,r⟩ := final_data ok
    rw [l,r,accepted ok]
    cases q with
    | refuse => contradiction
    | share =>
      exact ⟨funext fun i => by simp [expectedShared,allowed,code,patch,originalView],
        funext fun i => by simp [expectedPrivate,allowed,code,privateView]⟩
    | copy =>
      constructor
      · exact funext fun _ => by simp [expectedShared,allowed,code,originalView]
      · funext i
        change expectedPrivate m p .copy i = privateView (separate m) (some (patch p,visible m)) i
        unfold expectedPrivate privateView visible patch
        split <;> simp_all only [true_and,ite_true,ite_false]

variable {n : Memory} {j' : Request} {r : Route}

theorem original_pair (start : shared m = shared n)
    (same : originalRelease m p q = originalRelease n j' r) :
    shared (after m p q) = shared (after n j' r) := by
  rw [(release _ _ _).1,(release n _ _).1,start,same]

theorem private_pair (start : separate m = separate n)
    (same : privateRelease m p q = privateRelease n j' r) :
    separate (after m p q) = separate (after n j' r) := by
  rw [(release _ _ _).2,(release n _ _).2,start,same]

theorem caller_pair (same : offer m p = offer n j') (q : Route) :
    (applyRequest m p q).answer = (applyRequest n j' q).answer := by
  rw [applyRequest,applyRequest,same]
  split <;> rfl

end Catena.Interaction.Storage.Record
