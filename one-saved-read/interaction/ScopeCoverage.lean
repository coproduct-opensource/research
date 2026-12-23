import ScopeBoundaries

/-! No prefix is lost or invented by the compiler. One canonical
    image suffices for all cut points, including those after the
    reservation but before the first payload access. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

def canonicalDevice (t : Term n) (s : Arm.Core) : Device :=
  ⟨emit (normalize t),Arm.image,s,Option.none⟩

theorem installed_image : Arm.bind Arm.image = true :=
  (Arm.bound _).mpr Arm.decoded_image

theorem open_device (b : Fits n) (h : Admitted c t) (s : Arm.Core) :
    (check c t (canonicalDevice t s).bytes && Arm.bind (canonicalDevice t s).image) = true :=
  Bool.and_eq_true_iff.mpr ⟨(checks _ _ _).mpr ⟨b,rfl,h⟩,installed_image⟩

theorem leaves (b : Fits n) (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (s : Arm.Core) :
    let x := choose a c t j
    let o := effectiveCall a c t j
    drive a c t j (canonicalDevice t s) .returned =
      some (record c.price j.mem (.custody x o.events (some o.answer))) := by
  rw [drive.eq_def,ite_eq_left (open_device b h _)]
  dsimp only [canonicalDevice]
  rw [compiled a h b]
  change later j t (canonicalDevice t s) (choose a c t j) Option.none = _
  rw [later.eq_def]
  dsimp only [rawFor,canonicalDevice,Option.getD]
  rw [ite_eq_left rfl]
  change (Arm.execute Arm.image (prepare t j (choose a c t j)) j.req
    (code (choose a c t j).route) s).map
    (fun out => material t j (choose a c t j) out.events (some out.answer)) = _
  rw [Arm.machine installed_image,commit,parses,(chosen h a j).2,transfer h,Option.map_some]
  exact congrArg some (observe_memory (correct_price h a j) _ _ _ List.prefix_rfl)

theorem holds (b : Fits n) (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (s : Arm.Core) (p : Cut j.mem j.req (choose a c t j).route xs) :
    ∃ k, k ≤ 59 ∧ drive a c t j (canonicalDevice t s) (.instruction k) =
      some (record c.price j.mem (.custody (choose a c t j) xs Option.none)) := by
  have v : Cut (prepare t j (choose a c t j)) j.req (choose a c t j).route xs := by
    rw [Cut,(chosen h a j).2,transfer h]
    exact p
  obtain ⟨k,l,e⟩ := stop_complete installed_image t j s _ v
  refine ⟨k,l,?_⟩
  rw [drive.eq_def,ite_eq_left (open_device b h _)]
  dsimp only [canonicalDevice]
  rw [compiled a h b]
  change later j t (canonicalDevice t s) (choose a c t j) (some k) = _
  rw [later.eq_def]
  dsimp only [rawFor,canonicalDevice,Option.getD]
  rw [ite_eq_left rfl]
  change (stopAt Arm.image (prepare t j (choose a c t j)) j.req
    (code (choose a c t j).route) s k).map
    (fun ys => material t j (choose a c t j) ys Option.none) = _
  rw [e,Option.map_some,observe_memory (correct_price h a j) t j _ p]

theorem enumerate (b : Fits n) (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (s : Arm.Core) (z : Moment n) (l : Follows (choose a c t j) j.mem j.req z) :
    ∃ k, drive a c t j (canonicalDevice t s) k = some (record c.price j.mem z) := by
  cases l with
  | start => exact ⟨.initial,by rw [drive.eq_def,ite_eq_left (open_device b h _)]⟩
  | issued => exact ⟨.dispatch,by rw [drive.eq_def,ite_eq_left (open_device b h _)];rfl⟩
  | @reads ys d =>
    refine ⟨.probe ys.length,?_⟩
    rw [drive.eq_def,ite_eq_left (open_device b h _)]
    have x := observing a h j b ys.length
    rw [(initial_iff _ _).mp d] at x
    exact x
  | custody k =>
    obtain ⟨i,_,f⟩ := holds b h a j s k
    exact ⟨.instruction i,f⟩
  | exit => exact ⟨.returned,leaves b h a j s⟩

theorem all_cuts (b : Fits n) (h : Admitted c t) (a : Audit.Batch n) (j : Job n)
    (s : Arm.Core) (r : Entry n) :
    (Realized a c t j r ↔ Path a c t j r) ∧
    (Path a c t j r ↔ ∃ k, drive a c t j (canonicalDevice t s) k = some r) := by
  have f : Path a c t j r → ∃ k, drive a c t j (canonicalDevice t s) k = some r := by
    intro y
    obtain ⟨k,l⟩ := enumerate b h a j s _ y.1
    exact ⟨k,l.trans (congrArg some y.2.symm)⟩
  have g : (∃ k, drive a c t j (canonicalDevice t s) k = some r) → Realized a c t j r :=
    fun ⟨i,e⟩ => ⟨_,i,e⟩
  exact ⟨⟨fun y => (realization y).2,fun y => g (f y)⟩,f,fun w => (realization (g w)).2⟩

end Catena.Custody
