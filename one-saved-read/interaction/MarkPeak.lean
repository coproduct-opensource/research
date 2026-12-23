import MarkFan

/-! The exact maximum over all protocols and inputs of a given
width at one level. This requires all recodings. Any omitted test
can only enlarge the set of passing transfers. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

open Ink
variable {P : Levels} {B X Y : Diagram P} {p : Level P}

theorem slot_count (n : Nat) : (rows (slots n)).length = n :=
  (listing (slots n) (List.finRange n) List.mem_finRange (List.nodup_finRange _)).trans
    List.length_finRange

theorem no_growth (t : Triple B p) {F : Transfer B X Y}
    (u : Uniform F) (d : Distinguishes F p) : units Y p ≤ units X p := by
  have w : ChecksAt t F := fun _ => u _
  have k : Function.Injective (localOrigin w) := by
    intro y z e
    by_cases ne : y = z
    · exact ne
    obtain ⟨i,m⟩ := d y z ne
    exact False.elim (m (by rw [localRead w y,localRead w z,e]))
  have s := mapped (localOrigin w) (cleaned (Y.cells p).values)
    (fun _ _ _ _ e => k e)
  exact map_count (k:=rows (X.cells p)) s (fun {_} _ => listed _ _)

def peak (B : Diagram P) (p : Level P) (n : Nat) :=
  if Nonempty (Triple B p) then n else ceiling n

theorem capped (cal : Calibrated B) {F : Transfer B X Y}
    (u : Uniform F) (d : Distinguishes F p) :
    units Y p ≤ peak B p (units X p) := by
  unfold peak
  split
  · rename_i h
    obtain ⟨t⟩ := h
    exact no_growth t u d
  · obtain ⟨t⟩ := pairOf cal p
    exact Nat.le_trans (capacity ((all_iff F).mpr u) d) (upper t X)

def Maximum (B : Diagram P) (p : Level P) (n k : Nat) :=
  (∀ {X Y : Diagram P} (F : Transfer B X Y), Uniform F → Distinguishes F p →
    units X p = n → units Y p ≤ k) ∧
  ∃ X Y : Diagram P, ∃ F : Transfer B X Y, Uniform F ∧ Responsive F ∧
    (∀ q, units X q = n) ∧ units Y p = k

theorem return_all (cal : Calibrated B) (n : Nat) :
    ∃ X : Diagram P, ∃ F : Transfer B X X, Uniform F ∧ Responsive F ∧
      ∀ q, units X q = n := by
  let X : Diagram P := ⟨fun _ => slots n, fun _ => id, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact ⟨X,wires (skip X),stable _,cal X,fun _ => slot_count n⟩

theorem exact_peak (cal : Calibrated B) (p : Level P) (n : Nat) :
    Maximum B p n (peak B p n) := by
  refine ⟨fun _ u d e => e ▸ capped cal u d,?_⟩
  obtain ⟨X,F,u,d,c⟩ := return_all cal n
  unfold peak
  split
  · exact ⟨X,X,F,u,d,c,c p⟩
  · rename_i poor
    cases n with
    | zero => exact ⟨X,X,F,u,d,c,c p⟩
    | succ m =>
      let A := slots (m+1)
      let z : A.val := ⟨0,Nat.zero_lt_succ _⟩
      let J := fan (A:=A) p z
      have q := hit (A:=A) cal poor z
      rw [slot_count] at q
      exact ⟨J,_,sample (allTests B) J,(all_iff _).mp (tested _ _),
        retained cal _ _,fun _ => slot_count _,q⟩

theorem widths : ceiling 0 = 0 ∧ ceiling 1 = 1 ∧ ceiling 2 = 2 ∧
    ceiling 3 = 8 ∧ ceiling 4 = 128 ∧ ceiling 5 = 32768 ∧ ceiling 6 = 2147483648 :=
  by decide

end Catena.Marks
