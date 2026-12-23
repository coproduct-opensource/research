import EditRange

/-! Every payload access is inside an approved allocation. The memory outside both payload areas and the audit fields remains fixed, including at an interrupted prefix. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}

def Mutates (slot : Nat) : Access → Prop
  | .read .. => False
  | .write j _ => slot = j

def stable (slot : Nat) (events : List Access) := ∀ e ∈ events, ¬ Mutates slot e

variable {xs ys : List Access}

theorem stable_mem (h : stable i xs) (m : Memory) : applyAll m xs i = m i := by
  induction xs generalizing m with
  | nil => rfl
  | cons a tail ih =>
    have next : applyAll (applyOne m a) tail i = applyOne m a i :=
      ih (fun e k => h e (.tail _ k)) _
    exact next.trans (by cases a; exact rfl; exact untouched (h _ (.head _)))

theorem stable_append : stable i (xs ++ ys) ↔ stable i xs ∧ stable i ys := by
  exact ⟨fun h => ⟨fun e k => h e (List.mem_append_left _ k),
    fun e k => h e (List.mem_append_right _ k)⟩,fun h e k =>
      (List.mem_append.mp k).elim (h.1 e) (h.2 e)⟩

theorem at_cut (h : stable i ys) (part : xs <+: ys) : stable i xs :=
  fun _ k => h _ (part.subset k)

theorem touched (good : Permitted m p q) (e : Access)
    (k : e ∈ edit m p q) (write : Mutates i e) :
    8 ≤ i ∧ i < 12 := by
  have cap := good.2.2.1.2.2.2.1
  have step := range_access good e k
  cases e with
  | read => contradiction
  | write j w =>
    change i = j at write
    subst j
    rcases step with ⟨_,⟨n,l,rfl⟩,_⟩|⟨_,n,l,rfl⟩
    · exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le l cap) (by decide : 2 ≤ 4)) 8⟩
    · exact ⟨Nat.le_trans (by decide : 8 ≤ 10) (Nat.le_add_right _ _),
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le l cap) 10⟩

theorem edit_away (good : Permitted m p q) (other : i < 8 ∨ 12 ≤ i) :
    stable i (edit m p q) := by
  intro e mem w
  have ok := touched good e mem w
  exact other.elim (Nat.not_lt_of_ge ok.1) (Nat.not_le_of_lt ok.2)

theorem stable_reserve :
    stable i (reserve p q) ↔ i ≠ 6 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 := by
  simp [stable,reserve,Mutates]

theorem stable_finish :
    stable i [finish q] ↔ i ≠ 7 := by simp [stable,finish,Mutates]

theorem frame (other : i < 6 ∨ 15 ≤ i) (part : xs <+: (applyRequest m p q).events) :
    applyAll m xs i = m i := by
  apply stable_mem
  refine at_cut ?_ part
  rw [applyRequest]
  split
  · rename_i k
    simp only [allowed,changes,stable_append,stable_reserve,stable_finish]
    have avoid : ∀ j, 6 ≤ j → j < 15 → i ≠ j :=
      fun j l r e => other.elim (fun p => Nat.not_lt_of_ge (e.symm ▸ l) p)
        (fun p => Nat.not_le_of_lt r (e ▸ p))
    exact ⟨⟨⟨avoid 6 (by decide) (by decide),avoid 12 (by decide) (by decide),
      avoid 13 (by decide) (by decide),avoid 14 (by decide) (by decide)⟩,
      edit_away (offer_iff.mp k) (other.imp (fun l => Nat.lt_trans l (by decide))
        (Nat.le_trans (by decide : 12 ≤ 15)))⟩,avoid 7 (by decide) (by decide)⟩
  · exact fun _ k => nomatch k

end Catena.Interaction.Storage.Record
