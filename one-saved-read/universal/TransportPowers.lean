import TransportTests
import Elementary

/-! Universality of policy codes and the elementary structure
    pass to any equivalent presentation of the observation category. -/
set_option backward.match.sparseCases false
universe u v
namespace Catena.Universal.Comparison

universe w z
variable {C : Frame.{u,v}} {D : Frame.{w,z}} {X Y Z A B E T : C.Obj}

variable (F : Interpretation C D) (H : AllMatches D) (p : Power (F.obj A)) (i : Iso (F.obj B) p.obj)

def member : Test (B ⊠ A) :=
  descend F (pull H (separate F B A ≫ extend i.to (F.obj A)) p.member)

theorem evaluates (b : T ⟶ B) (a : T ⟶ A) :
    (member F H p i).accepts (b ⋈ a) ↔ p.member.accepts (F.map b ≫ i.to ⋈ F.map a) := by
  change p.member.accepts (F.map (b ⋈ a) ≫ (separate F B A ≫ extend i.to (F.obj A))) ↔ _
  rw [← D.assoc,joint,extend_pair]

def transport : Power A where
  obj := B
  member := member F H p i
  quoteTest := by
    intro X r
    obtain ⟨q,hq⟩ := lift_pair F r
    obtain ⟨d,w⟩ := p.quoteTest q
    obtain ⟨c,hc⟩ := F.full (d ≫ i.back)
    refine ⟨c,?_⟩
    intro T x a
    rw [evaluates,F.composition,hc,D.assoc,D.assoc,i.returnTrip,D.right,w,hq]
  ext := by
    intro X c d e
    apply F.faithful
    apply cancel_right i
    refine power_detects F p _ _ ?_
    intro T x u
    obtain ⟨a,rfl⟩ := F.full u
    rw [← D.assoc,← D.assoc,← F.composition,← F.composition,
      ← evaluates F H p i,← evaluates F H p i]
    exact e x a

include F in
theorem elementary (d : Elementary D) : Elementary C := by
  apply necessity (gluing F d.matchesAll)
  intro A
  obtain ⟨q⟩ := sufficiency d (F.obj A)
  obtain ⟨B,⟨j⟩⟩ := F.represents q.obj
  exact ⟨transport F d.matchesAll q j⟩

end Catena.Universal.Comparison
