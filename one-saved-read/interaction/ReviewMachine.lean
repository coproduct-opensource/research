import ReviewRepresentation

/-! Specialization uses only the public column of installed tickets.
    Start with every gate in the serial order. An admitted program
    can erase the demand and veto branches before executing any read. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats

variable {n : Nat} {s : Plan n} {c : Terms n}

/-- On unavailable or withheld evidence the guarded program refuses
    before making the probe. -/
def guard (ask : Fin n → Bool) (stop : Tape n → Fin n → Bool) :
    Tape n → Tape n → Tree n
  | _,[] => .endWith true
  | xs,i :: ys =>
      if ask i && !(stop xs i) then
        .ask i (fun b => if b then guard ask stop (xs ++ [i]) ys else .endWith false)
      else .endWith false

def ready (a : Batch n) (c : Terms n) (s : Plan n) (z : Fin n) (xs : Tape n) (i : Fin n) :=
  (demand a s).guest z i && !((forbid c s xs).guest z i)

def machine (a : Batch n) (c : Terms n) (s : Plan n) (z : Fin n) :=
  guard (fun i => (demand a s).guest z i) (fun xs i => (forbid c s xs).guest z i)
    [] (s z)

theorem justified (a : Batch n) (f : Form s) (g : Clear c s) (p : Fin n)
    (xs ys : Tape n) (i : Fin n) (e : s p = xs ++ i :: ys) :
    ready a c s (handle s p) xs i = true ∧
    (∀ w : Input n, handle s w.1 = handle s p → live w xs = true → c.grant w i = true) := by
  have v := g p xs i ys e
  have d := (public_schedule a f p i).mpr (List.mem_iff_append.mpr ⟨_,_,e⟩)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨d,by rw [v];rfl⟩,(permitted _ _ _ _ _).mp v⟩

theorem specialize (a : Batch n) (f : Form s) (g : Clear c s)
    {p : Fin n} {xs ys : Tape n} (e : s p = xs ++ ys) :
    guard (fun i => (demand a s).guest (handle s p) i)
      (fun ps i => (forbid c s ps).guest (handle s p) i) xs ys = code ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons j js ih =>
    have yes := (justified a f g p xs js j e).1
    have next : s p = (xs ++ [j]) ++ js := by rw [e,List.append_assoc]; rfl
    erw [guard,ite_eq_left yes,code,ih next]

theorem erase (a : Batch n) (k : s ∈ candidates c) (p : Fin n) :
    machine a c s (handle s p) = code (s p) := by
  obtain ⟨f,g,_⟩ := (decision _ _).mp k
  have r := (f.exactClass _ _).mp (handle_mem f p)
  unfold machine
  rw [← r]
  exact specialize a f g (xs:=[]) rfl

theorem execute (a : Batch n) (k : s ∈ candidates c) (w : Input n) :
    walk (cell a w) (machine a c s (handle s w.1)) = (tape s w,w.2) ∧
    (Audit.compile s).run w (tape s w) w.2 ∧
    Covers c w (tape s w) ∧ (w.2 = true ↔ Federation.Exact (service w)) := by
  obtain ⟨f,h⟩ := (admission a).mp k
  have r := attain f w
  rw [erase a k,actual]
  exact ⟨(compiled f _ _ _).mp r,r,h.2.1 r,(h.1 r).trans (certified _ _)⟩

/-- A withdrawn grant on a live prefix cannot be optimized away. -/
theorem stops (a : Batch 2) :
    machine a withheld aFirst 0 = .endWith false ∧
    walk (cell a (0,true)) (code (aFirst 0)) = ([0,1],true) := by
  have m : (forbid withheld aFirst []).guest (0:Fin 2) (0:Fin 2) = true := by decide
  constructor
  · change guard _ _ [] [(0:Fin 2),1] = _
    rw [guard]
    have k : ready a withheld aFirst 0 [] 0 = false := by
      unfold ready
      erw [m,Bool.not_true,Bool.and_false]
    exact ite_eq_right (show ¬ ready a withheld aFirst 0 [] 0 = true from
      fun e => Bool.noConfusion (e.symm.trans k))
  · rw [actual]
    exact yes _ _

end Catena.Audit.Geometry
