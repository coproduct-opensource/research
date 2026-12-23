import SufficientDesks

/-! Installation rights are ordered by inclusion. Extra
    authority can carry a fee even if unused for a given subject. -/
namespace Catena.Federation

inductive Control where
  | c | k | q | a | h | t | b | u | v | j
  deriving Repr, DecidableEq

def controls := [Control.c,.k,.q,.a,.h,.t,.b,.u,.v,.j]

def has (s : Settings) : Control → Bool
  | .c => s.cloud
  | .k => s.cluster
  | .q => s.approval
  | .a => s.app
  | .h => s.proxy
  | .t => s.translate
  | .b => s.consumer
  | .u => s.upstream
  | .v => s.downstream
  | .j => s.joint

def select (f : Control → Bool) : Settings :=
  ⟨f .c,f .k,f .q,f .a,f .h,f .t,f .b,f .u,f .v,f .j⟩

theorem covers (i : Control) : i ∈ controls := by cases i <;> decide

def included (a b : Settings) := controls.all fun i => !(has a i) || has b i

theorem subset {a b : Settings} :
    included a b = true ↔ ∀ i, has a i = true → has b i = true := by
  rw [included,List.all_eq_true]
  constructor
  · intro h i k
    have d := h i (covers i)
    simpa [k] using d
  · intro h i _
    cases k : has a i
    · rfl
    · simpa [k] using h i k

variable {a b c : Settings}

theorem sub_refl (s : Settings) : included s s = true := subset.mpr (fun _ h => h)

theorem sub_trans (u : included a b = true) (v : included b c = true) :
    included a c = true := subset.mpr fun i k => subset.mp v i (subset.mp u i k)

theorem sub_same (u : included a b = true) (v : included b a = true) : a = b := by
  have e (i : Control) : has a i = has b i :=
    Bool.eq_iff_iff.mpr ⟨subset.mp u i, subset.mp v i⟩
  exact congrArg select (funext e)

def fee : Control → Nat
  | .j => 3
  | .c | .k | .q | .a | .h | .t | .b | .u | .v => 1

def delay : Control → Nat
  | .j => 5
  | .c => 3
  | .k | .b | .v => 2
  | .q | .a | .h | .t | .u => 1

def workAt (s : Settings) (i : Control) :=
  if has s i then 2 + fee i else 0

def lagAt (s : Settings) (i : Control) :=
  if has s i then delay i else 0

def work (s : Settings) := 2 + (controls.map (workAt s)).sum
def rounds (s : Settings) := 2 + controls.foldr (fun i n => max (lagAt s i) n) 0

theorem charge_mono (u : included a b = true) (is : List Control) :
    (is.map (workAt a)).sum ≤ (is.map (workAt b)).sum := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is h =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ h
    unfold workAt
    cases k : has a i
    · exact Nat.zero_le _
    · simp only [subset.mp u i k,Nat.le_refl]

theorem delay_mono (u : included a b = true) (is : List Control) :
    is.foldr (fun i n => max (lagAt a i) n) 0 ≤
      is.foldr (fun i n => max (lagAt b i) n) 0 := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is h =>
    simp only [List.foldr_cons]
    have e : lagAt a i ≤ lagAt b i := by
      unfold lagAt
      cases k : has a i
      · exact Nat.zero_le _
      · simp only [subset.mp u i k,Nat.le_refl]
    exact Nat.max_le.mpr ⟨Nat.le_trans e (Nat.le_max_left _ _),
      Nat.le_trans h (Nat.le_max_right _ _)⟩

theorem cost_mono (u : included a b = true) :
    work a ≤ work b ∧ rounds a ≤ rounds b :=
  ⟨Nat.add_le_add_left (charge_mono u controls) _,Nat.add_le_add_left (delay_mono u controls) _⟩

end Catena.Federation
