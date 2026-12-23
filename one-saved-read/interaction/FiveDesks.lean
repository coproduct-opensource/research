import WindowClosure
import MeaningCheck

/-! A serial reference with independent scope, group, approval
    and local grant. The four routes below are separately audited. -/
namespace Catena.Federation

inductive Group where
  | absent | reader | writer
  deriving Repr, DecidableEq

structure Row where
  old : Group
  new : Group
  before : Bool
  after : Bool
  home : Bool
  target : Bool
  exception : Bool
  tick : Nat
  deriving Repr, DecidableEq

def writer (g : Group) := decide (g = .writer)
def member (g : Group) := decide (g ≠ .absent)
def localScope (r : Row) := decide (r.home = r.target)
def localGrant (r : Row) := r.exception && r.target

/-- A reference independent of copy times, control choices and routes. -/
def groupNow (r : Row) := if r.tick < 3 then r.old else r.new
def approvalNow (r : Row) := if r.tick < 3 then r.before else r.after
def due (r : Row) := localScope r && writer (groupNow r) && approvalNow r

/-- Only acquisition of a new writer is excluded in the theorem.
    The fixed grid uses the stronger non-increasing group condition. -/
def Falling (r : Row) := r.new = .writer → r.old = .writer

inductive Branch where
  | cluster | app | header | standing
  deriving Repr, DecidableEq

def reference (r : Row) : Branch → Bool
  | .standing => localGrant r
  | .cluster | .app | .header => due r

structure Settings where
  cloud : Bool
  cluster : Bool
  approval : Bool
  app : Bool
  proxy : Bool
  translate : Bool
  consumer : Bool
  upstream : Bool
  downstream : Bool
  joint : Bool
  deriving Repr, DecidableEq

def base : Settings :=
  ⟨false,false,false,false,false,false,false,false,false,false⟩

def cached (r : Row) (fresh : Bool) (age : Nat) :=
  if r.tick < 3 + (if fresh then 0 else age) then r.old else r.new

def endorse (r : Row) (q : Bool) :=
  if r.tick < 3 + (if q then 0 else 1) then r.before else r.after

def proxyMeaning (strict : Bool) : Crossing Group Bool Bool :=
  ⟨if strict then writer else member,writer,id⟩

inductive Role where
  | none | browse | edit
  deriving DecidableEq, Repr

def mapping : Group → Role
  | .absent => .none
  | .reader => .browse
  | .writer => .edit

def writerRole (x : Role) := decide (x = .edit)

def cloudMeaning : Crossing Group Role Bool := ⟨mapping,writer,writerRole⟩
def clusterMeaning : Crossing Role Bool Bool := ⟨writerRole,writerRole,id⟩
def appMeaning : Crossing Group Group Bool := ⟨id,writer,writer⟩
def headerMeaning : Crossing Bool Bool Bool := ⟨id,id,id⟩

def Consistent (s : Settings) :=
  Coherent cloudMeaning ∧ Coherent clusterMeaning ∧ Coherent appMeaning ∧
  Coherent (proxyMeaning s.translate) ∧ Coherent headerMeaning

theorem meaning (s : Settings) : Consistent s ↔ s.translate = true := by
  constructor
  · intro c
    have e := c.2.2.2.1 .reader
    cases h : s.translate with
    | false => rw [h] at e; contradiction
    | true => rfl
  · intro e
    refine ⟨fun x => by cases x <;> rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
    rw [e]
    exact fun _ => rfl

inductive Gate where
  | scope | cloudMember | clusterMember | kApproval | appRole | currentApproval
  | proxyRole | consumerRole | proxyScope | appScope | central | exception
  deriving Repr, DecidableEq

def openAt (s : Settings) (r : Row) : Gate → Bool
  | .scope => localScope r
  | .cloudMember => writer (cached r s.cloud 2)
  | .clusterMember => writer (cached r s.cluster 5)
  | .kApproval => endorse r s.approval
  | .appRole => writer (cached r s.app 6)
  | .currentApproval => approvalNow r
  | .proxyRole => (proxyMeaning s.translate).send (cached r s.proxy 3)
  | .consumerRole => !(s.consumer) || writer (cached r s.proxy 3)
  | .proxyScope => !(s.upstream) || localScope r
  | .appScope => !(s.downstream) || localScope r
  | .central => !(s.joint) || (writer (groupNow r) && localScope r)
  | .exception => localGrant r

def gates : Branch → List Gate
  | .cluster => [.scope,.cloudMember,.clusterMember,.kApproval,.central]
  | .app => [.scope,.appRole,.currentApproval,.central]
  | .header => [.proxyRole,.consumerRole,.proxyScope,.appScope,.currentApproval,.central]
  | .standing => [.exception]

def grants (s : Settings) (r : Row) (b : Branch) := (gates b).all (openAt s r)

def Exact (s : Settings) := ∀ r, Falling r → ∀ b, grants s r b = reference r b

def blueprint (s : Settings) :=
  s.approval && (s.joint || (s.app && s.proxy && (s.cloud || s.cluster) &&
    (s.translate || s.consumer) && (s.upstream || s.downstream)))

def branches := [Branch.cluster,.app,.header,.standing]

end Catena.Federation
