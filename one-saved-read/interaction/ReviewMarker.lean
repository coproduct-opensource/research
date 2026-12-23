import ReviewPressure

/-! One literal equality filter suffices. The output value is one
    positive ledger entry. The reviewer need not ask the service to
    implement arbitrary joins, complements or delegation. -/
namespace Catena.Audit.Geometry

open Catena.Universal Catena.Universal.Views

open Formats
variable {A B H X : Site} {K : Kit} {n b k : Nat} {d : Desk n} {a : Batch n}

def constant (A : Site) (x : H.owner.val) : Move A H :=
  ⟨fun _ => x,fun _ => H.report x,fun _ => rfl⟩

/-- Keep exactly the rows matching one fixed value. The two checks
    use the same value, restricted to the appropriate view. -/
def FilterAt (K : Kit) (H : Site) (x : H.owner.val) :=
  ∀ A, K.has A → ∀ f : Move A H,
    ∃ D, K.has D ∧ ∃ m : Move D A, Log f (constant A x) m

def mark (x y z : H.owner.val) (e : H.report x = H.report y) (p : Mask A) :
    Move A H where
  owner t := if p.owner t then x else if p.guest (A.report t) then y else z
  guest u := if p.guest u then H.report x else H.report z
  preserves t := by
    cases u : p.owner t
    · cases v : p.guest (A.report t)
      · rfl
      · exact e.symm
    · rw [p.down t u]; rfl

theorem filter_test {x y z : H.owner.val} (e : H.report x = H.report y)
    (d : x ≠ y) (w : H.report x ≠ H.report z) {m : Move X A}
    (i : Monic (C:=model) m) :
    Log (mark x y z e (Views.compile m)) (constant A x) m := by
  refine ⟨private_mono _ i,public_mono _ i,?_,?_⟩
  · intro u
    rw [← Finite.member_iff (A:=X.owner) (X:=A.owner)]
    change (Views.compile m).owner u = true ↔
      (if (Views.compile m).owner u then x
       else if (Views.compile m).guest (A.report u) then y else z) = x
    have f : z ≠ x := fun k => w (congrArg H.report k.symm)
    cases (Views.compile m).owner u <;> cases (Views.compile m).guest (A.report u) <;>
      simp [Ne.symm d,f]
  · intro v
    rw [← Finite.member_iff (A:=X.guest) (X:=A.guest)]
    change (Views.compile m).guest v = true ↔
      (if (Views.compile m).guest v then H.report x else H.report z) = H.report x
    cases (Views.compile m).guest v <;> simp [Ne.symm w]

theorem from_filter (h : K.has H) {x y z : H.owner.val}
    (e : H.report x = H.report y) (d : x ≠ y) (w : H.report x ≠ H.report z)
    (t : FilterAt K H x) : Formats.Complete K := by
  intro X
  have p : Formats.Private K := ⟨H,h,x,y,d,e⟩
  have v : Recordable K (visible Finite.bit) := ⟨H,h,publicPair H x z,
    (monic_iff _).mpr ⟨two_values (fun m => w (congrArg H.report m)),two_values w⟩⟩
  obtain ⟨A,r,m,i⟩ := name_all p v X
  obtain ⟨D,q,_,g⟩ := t A r (mark x y z e (Views.compile m))
  exact ⟨D,q,g.equivalent (filter_test e d w i)⟩

/-- The issuer chooses the record and a single position for the
    equality filter. The filter returns the full matching subtable. -/
def Service (K : Kit) (a : Batch n) (k b : Nat) :=
  ∃ d, Correct a d ∧ Channels d k ∧ Bounded d b ∧
    ∃ H, K.has H ∧ ∃ l : Ledger d H, ∃ i, FilterAt K H (l.save (i,true))

theorem complete_from_service (g : b < n) (h : Service K a k b) :
    Formats.Complete K ∧ n ≤ k*b := by
  obtain ⟨d,r,q,u,H,v,l,i,f⟩ := h
  obtain ⟨j,t⟩ := separates i r u g
  have pair : H.report (l.save (i,true)) ≠ H.report (l.save (j,true)) :=
    fun e => t ((l.shows _ _).mp e)
  exact ⟨from_filter v ((l.shows (i,true) (i,false)).mpr rfl) (l.remembers i) pair f,capacity r q u⟩

theorem service_threshold (g : b < n) (a : Batch n) (k : Nat) (K : Kit) :
    Service K a k b ↔ Formats.Complete K ∧ n ≤ k*b := by
  refine ⟨complete_from_service g,?_⟩
  intro m
  obtain ⟨r,d,h,l,u,H,v,⟨t⟩⟩ := (pressure g a k K).mpr m
  exact ⟨d,h,l,u,H,v,t,⟨b,g⟩,fun _ p f => r p v f _⟩

end Catena.Audit.Geometry
