import FiveDesks

/-! Six checks on four histories force all clauses of the
    installation rule. None assumes that the repair was produced by
    the mask search. -/
namespace Catena.Federation

def t3 (g h : Group) (p q home : Bool) : Row :=
  ⟨g,h,p,q,home,true,false,3⟩

def ada := t3 .writer .absent true true true
def ben := t3 .reader .reader true true true
def cy := t3 .writer .writer true true false
def gus := t3 .writer .writer true true true
def hui := t3 .writer .writer false true true

def Basis (s : Settings) :=
  grants s hui .cluster = true ∧ grants s ada .cluster = false ∧
  grants s ada .app = false ∧ grants s ada .header = false ∧
  grants s ben .header = false ∧ grants s cy .header = false

theorem challenges {s : Settings} (h : Exact s) : Basis s := by
  have w : Falling ada := fun e => Group.noConfusion e
  exact ⟨h hui (fun _ => rfl) _,h ada w _,h ada w _,h ada w _,
    h ben (fun e => Group.noConfusion e) _,h cy (fun _ => rfl) _⟩

theorem cluster_age (s : Settings) : grants s hui .cluster = s.approval := by
  cases s with
  | mk c k a p h t b u v j =>
    cases c <;> cases k <;> cases a <;> cases j <;> rfl

theorem cloud_pair (s : Settings) : grants s ada .cluster =
    (!(s.joint) && !(s.cloud) && !(s.cluster)) := by
  cases s with
  | mk c k a p h t b u v j =>
    cases c <;> cases k <;> cases a <;> cases j <;> rfl

theorem app_copy (s : Settings) : grants s ada .app = (!(s.joint) && !(s.app)) := by
  cases s with
  | mk c k a p h t b u v j =>
    cases p <;> cases j <;> rfl

theorem proxy_copy (s : Settings) : grants s ada .header = (!(s.joint) && !(s.proxy)) := by
  cases s with
  | mk c k a p h t b u v j =>
    cases h <;> cases t <;> cases j <;>
      simp [grants,gates,openAt,proxyMeaning,ada,t3,cached,localScope,member,writer,groupNow,approvalNow]

theorem proxy_read (s : Settings) : grants s ben .header =
    (!(s.joint) && !(s.translate) && !(s.consumer)) := by
  cases s with
  | mk c k a p h t b u v j =>
    cases t <;> cases b <;> cases j <;>
      simp [grants,gates,openAt,proxyMeaning,ben,t3,cached,localScope,member,writer,groupNow,approvalNow]

theorem proxy_home (s : Settings) : grants s cy .header =
    (!(s.joint) && !(s.upstream) && !(s.downstream)) := by
  cases s with
  | mk c k a p h t b u v j =>
    cases t <;> cases u <;> cases v <;> cases j <;>
      simp [grants,gates,openAt,proxyMeaning,cy,t3,cached,localScope,writer,member,groupNow,approvalNow]

theorem either_bit (x y : Bool) : (x = false → y = true) ↔ x = true ∨ y = true := by
  cases x <;> simp

theorem critical (s : Settings) : Basis s ↔ blueprint s = true := by
  unfold Basis
  rw [cluster_age,cloud_pair,app_copy,proxy_copy,proxy_read,proxy_home]
  unfold blueprint
  cases j : s.joint <;> simp [either_bit]
  intro _
  exact ⟨fun ⟨x,p,h,y,z⟩ => ⟨⟨⟨⟨p,h⟩,x⟩,y⟩,z⟩,fun ⟨⟨⟨⟨p,h⟩,x⟩,y⟩,z⟩ => ⟨x,p,h,y,z⟩⟩

end Catena.Federation
