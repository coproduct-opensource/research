import MarkMass

/-! Every nonnegative valuation of the observed marks is allowed.
A single responsive slot can test a unit price. The operational tests
do not assume a total or a permutation of origins. -/
set_option backward.match.sparseCases false
namespace Catena.Marks

open Catena.Universal.Finite

variable {P : Levels} {X Y B : Diagram P} {p : Level P}

def amount (d : Map X B) (v : Row B p → Nat) :=
  mass (X.cells p) (fun x => v (d.read p x))

def Contracts (F : Transfer B X Y) (p : Level P) :=
  ∀ d (v : Row B p → Nat), amount (F d) v ≤ amount d v

def Retains (F : Transfer B X Y) (p : Level P) :=
  ∀ d (v : Row B p → Nat), amount d v ≤ amount (F d) v

def Conserves (F : Transfer B X Y) (p : Level P) :=
  ∀ d (v : Row B p → Nat), amount (F d) v = amount d v

def coin (a : Triple B p) (v : Row B p) := if v = shade a .red then 1 else 0

theorem lone (a : Triple B p) (x : Row X p) (y : Row X p) :
    coin a ((singled a x).read p y) = if y = x then 1 else 0 := by
  have no : shade a .blank ≠ shade a .red :=
    fun h => absurd (a.separate h) (by decide)
  by_cases k : y = x <;> simp [coin,singled,here,dot,k,no]

theorem priced (a : Triple B p) (x : Row X p) : amount (singled a x) (coin a) = 1 :=
  pinned (A:=X.cells p) x _ (by simp [lone]) (fun z h => by simp [lone,h])

variable (f : Map Y X)

theorem increase (a : Triple B p) {y z : Row Y p} (ne : y ≠ z)
    (e : f.read p y = f.read p z) :
    2 ≤ amount (wires f (singled a (f.read p y))) (coin a) := by
  let v := fun t => coin a ((singled a (f.read p y)).read p (f.read p t))
  have pair : [y,z].Nodup := by simp [ne]
  have k := charged (r:=rows (Y.cells p)) v pair (fun {_} _ => listed _ _)
  have eq : value v [y,z] = 2 := by simp [value,v,lone,← e]
  exact eq ▸ k

theorem nonincrease (a : Triple B p) :
    Contracts (B:=B) (wires f) p ↔ Function.Injective (f.read p) := by
  constructor
  · intro h y z e
    by_cases ne : y = z
    · exact ne
    have k := Nat.le_trans (increase f a ne e) (h _ _)
    rw [priced] at k
    exact False.elim (Nat.not_succ_le_self _ k)
  · exact fun h d v => injected (A:=Y.cells p) (B:=X.cells p) (f.read p) h
      (fun x => v (d.read p x))

theorem nondecrease (a : Triple B p) :
    Retains (B:=B) (wires f) p ↔ Function.Surjective (f.read p) := by
  constructor
  · intro h x
    have k := h (singled a x) (coin a)
    rw [priced] at k
    let v := fun y => coin a ((singled a x).read p (f.read p y))
    obtain ⟨y,_,w⟩ := positive v (rows (Y.cells p)) k
    refine ⟨y,?_⟩
    by_cases e : f.read p y = x
    · exact e
    · simp [v,lone,e] at w
  · exact fun h d v => covered (A:=Y.cells p) (B:=X.cells p) (f.read p) h
      (fun x => v (d.read p x))

theorem unspent (a : Triple B p) : Conserves (B:=B) (wires f) p ↔
    Function.Injective (f.read p) ∧ Function.Surjective (f.read p) := by
  rw [← nonincrease f a,← nondecrease f a]
  constructor
  · exact fun h => ⟨fun d v => Nat.le_of_eq (h d v),fun d v => Nat.le_of_eq (h d v).symm⟩
  · exact fun h d v => Nat.le_antisymm (h.1 d v) (h.2 d v)

theorem accounting (a : Basis B) (F : Transfer B X Y) (u : Uniform F) (p : Level P) :
    (Distinguishes F p ↔ Contracts F p) ∧
    (Matters F p ↔ Retains F p) ∧
    (Distinguishes F p ∧ Matters F p ↔ Conserves F p) := by
  obtain ⟨g,rfl,_⟩ := recover a F u
  rw [no_copy g (a p),no_loss g (a p),unspent g (a p),
    nonincrease g (a p),nondecrease g (a p)]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end Catena.Marks
