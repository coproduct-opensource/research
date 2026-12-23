import EditEffect

/-! Separate the logical length from physical capacity. Obtain every possible lawful offset from the service contract, including the shorter record whose spare word is outside the logical allocation. -/
set_option backward.match.sparseCases false
namespace Catena.Interaction.Storage.Record

open Universal Universal.Finite
variable {m : Memory} {p : Request} {q : Route} {v : Word} {i j : Nat}

def InRange (m : Memory) (p : Request) :=
  (extent m = 1 ∧ p.index.toNat = 0) ∨
  (extent m = 2 ∧ p.index.toNat = 0) ∨
  (extent m = 2 ∧ p.index.toNat = 1)

theorem range (h : Valid m p) : InRange m p := by
  obtain ⟨_,_,_,cap,lt⟩ := h
  have bound := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt cap)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with z | o
  · rw [z] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le cap) with l|e
    · exact .inl ⟨UInt32.toNat_inj.mp (Nat.le_antisymm (Nat.le_of_lt_succ l) lt),z⟩
    · exact .inr (.inl ⟨UInt32.toNat_inj.mp e,z⟩)
  · rw [o] at lt
    exact .inr (.inr ⟨UInt32.toNat_inj.mp (Nat.le_antisymm cap lt),o⟩)

def InOriginal (m : Memory) (slot : Nat) :=
  ∃ n, n < (extent m).toNat ∧ slot = 8+n

def InPrivate (m : Memory) (slot : Nat) :=
  ∃ n, n < (extent m).toNat ∧ slot = 10+n

def Honors (m : Memory) (p : Request) (q : Route) : Access → Prop
  | .read slot w => q = .copy ∧ InOriginal m slot ∧ w = m slot
  | .write slot w =>
    (q = .share ∧ InOriginal m slot ∧ slot = 8+p.index.toNat ∧ w = p.value) ∨
    (q = .copy ∧ InPrivate m slot)

theorem range_access (good : Permitted m p q) :
    ∀ e ∈ edit m p q, Honors m p q e := by
  have valid := good.2.2.1
  have fits := valid.2.2.2.2
  have first : 0 < (extent m).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) fits
  intro e mem
  cases q with
  | refuse => contradiction
  | share =>
    obtain rfl := List.mem_singleton.mp mem
    exact .inl ⟨rfl,⟨_,fits,rfl⟩,rfl,rfl⟩
  | copy =>
    rcases List.mem_append.mp mem with early|last
    · rcases List.mem_append.mp early with one|two
      · simp only [cloneFirst,List.mem_cons,List.not_mem_nil,or_false] at one
        rcases one with rfl|rfl
        · exact ⟨rfl,⟨0,first,rfl⟩,rfl⟩
        · exact .inr ⟨rfl,0,first,rfl⟩
      · split at two
        · contradiction
        · rename_i larger
          have second : 1 < (extent m).toNat := by
            rcases range valid with ⟨same,_⟩ | ⟨big,_⟩ | ⟨big,_⟩
            · contradiction
            · rw [big];decide
            · rw [big];decide
          simp only [cloneNext,List.mem_cons,List.not_mem_nil,or_false] at two
          rcases two with rfl|rfl
          · exact ⟨rfl,⟨1,second,rfl⟩,rfl⟩
          · exact .inr ⟨rfl,1,second,rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨rfl,_,fits,rfl⟩

end Catena.Interaction.Storage.Record
