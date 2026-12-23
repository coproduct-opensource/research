import ScopeIssue

/-! Pass from an installed ticket table to code. Follow the true
    continuation to recover each list of probe instructions. This
    syntactic pass makes no paid calls. The stop on false is fixed. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

open Universal Universal.Views Audit.Geometry

variable {n : Nat} {c : Audit.Terms n} {t : Term n}

def yesPath : Audit.Tree n → Audit.Tape n
  | .endWith _ => []
  | .ask j k => j :: yesPath (k true)

theorem spine (xs : Audit.Tape n) : yesPath (Audit.code xs) = xs := by
  induction xs with
  | nil => rfl
  | cons j js ih => exact congrArg (List.cons j) ih

abbrev Tickets (t : Term n) :=
  Move (publicInput t.plan) (tickets (questions n))

def extract (t : Term n) (m : Tickets t) : Signature n :=
  ⟨fun i => yesPath (lower m (Audit.handle t.plan i)),keep t.guards⟩

def generate (t : Term n) (m : Tickets t) : List UInt8 := emit (extract t m)

theorem specializes (a : Audit.Batch n) (h : Admitted c t) :
    extract t (book a c t.plan) = normalize t := by
  refine injective_signature ?_ rfl
  exact funext fun j => (congrArg yesPath ((generated a c t.plan _).trans
    (erase a h j))).trans (spine _)

theorem differs (a : Audit.Batch 2) (g : List Offer) :
    generate ⟨Audit.aFirst,g⟩ (book a Audit.withheld Audit.aFirst) ≠
    emit (normalize ⟨Audit.aFirst,g⟩) := by
  intro e
  let t : Term 2 := ⟨Audit.aFirst,g⟩
  let m : Tickets t := book a Audit.withheld Audit.aFirst
  have first : (extract t m).plan 0 = [] :=
    congrArg yesPath ((generated a Audit.withheld Audit.aFirst 0).trans (stops a).1)
  have eq := congrArg (fun bs => (bs.drop 8).head?) e
  change some ((extract t m).plan 0).length.toUInt8 = some (2:UInt8) at eq
  rw [first] at eq
  contradiction

universe u v
variable {C : Frame.{u,v}} {K : Formats.Kit} {d : Nat} {seed : Audit.Batch d}

/-- The same names for a pair of interfaces serve every translation.
    A presenter may have several programs with equal source behavior.
    Uniqueness concerns its observable program arrows. -/
def Derived (P : Formats.Presenter C K) (a : Audit.Batch n) (c : Audit.Terms n)
    (t : Term n) (bs : List UInt8) :=
  ∃ X Y, ∃ i : Iso (C:=model) (P.form X).val (publicInput t.plan),
    ∃ j : Iso (C:=model) (P.form Y).val (tickets (questions n)),
    ∃ p : C.Term X Y, read P i j p = book a c t.plan ∧
      (∀ q, read P i j q = book a c t.plan → q = p) ∧
      generate t (read P i j p) = bs

theorem derived (P : Formats.Presenter C K) (u : Pilot K seed)
    (a : Audit.Batch n) (h : Admitted c t) :
    Derived P a c t (emit (normalize t)) := by
  have r := (represented P).mpr ((one_saving _ _).mp u).1
  obtain ⟨X,Y,i,j,g⟩ := lift_tables P r (publicInput t.plan) (tickets (questions n))
  obtain ⟨p,e,k⟩ := g (book a c t.plan)
  exact ⟨X,Y,i,j,p,e,k,(congrArg (generate t) e).trans
    (congrArg emit (specializes a h))⟩

theorem output_unique (P : Formats.Presenter C K) (a : Audit.Batch n)
    (h : Admitted c t) {bs : List UInt8} (v : Derived P a c t bs) :
    bs = emit (normalize t) := by
  obtain ⟨_,_,_,_,_,e,_,rfl⟩ := v
  exact (congrArg (generate t) e).trans (congrArg emit (specializes a h))

end Catena.Custody
