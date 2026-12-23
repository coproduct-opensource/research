import ScopeStop

/-! Observable instants. Issue, check and verdict each cost one.
    A probe is one paid exchange. The custodian receives control
    after the verdict and retains it through an interrupted edit.
    The fields of an observation can be wrong independently. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat}

inductive Moment (n : Nat) where
  | start
  | issued (key : Fin n)
  | reads (key : Fin n) (xs : Probes n)
  | custody (review : Trace n) (xs : List Access) (exit : Option Word)

def Moment.key : Moment n → Option (Fin n)
  | .start => Option.none
  | .issued z | .reads z _ => some z
  | .custody x _ _ => some x.handle

def Moment.queries : Moment n → Probes n
  | .reads _ xs => xs
  | .custody x _ _ => x.probes
  | _ => []

def Moment.fixed : Moment n → Nat
  | .start => 0
  | .issued _ => 1
  | .reads .. => 2
  | .custody .. => 3

def Moment.answer : Moment n → Option Bool
  | .custody x _ _ => some x.answer
  | _ => Option.none

def Moment.route : Moment n → Route
  | .custody x _ _ => x.route
  | _ => .refuse

def Moment.events : Moment n → List Access
  | .custody _ xs _ => xs
  | _ => []

def Moment.reply : Moment n → Option Word
  | .custody _ _ x => x
  | _ => Option.none

def Moment.meter (x : Moment n) (price : Audit.Price n) : Audit.Bill :=
  ⟨x.fixed + (x.queries.map fun i => price.units i.1).sum,
    x.fixed + (x.queries.map fun i => price.rounds i.1).sum⟩

/-- A stamp belongs to this call only. A retired block can contain
    an old receipt. With no writes that receipt is never reissued. -/
abbrev Stamp := Request × Route

def witness (m : Memory) (xs : List Access) : Option Stamp :=
  if xs.isEmpty || decide (receipt m = 0) then Option.none else some (log m,parse (receipt m))

structure Entry (n : Nat) where
  moment : Moment n
  post : Memory
  charge : Audit.Bill
  debit : Nat
  stamp : Option Stamp

def record (p : Audit.Price n) (m : Memory) (x : Moment n) : Entry n :=
  let y := applyAll m x.events
  ⟨x,y,x.meter p,cost x.events,witness y x.events⟩

/-- An implementation can report anything, including a false price
    or an unauthorized access. The interface fixes only the phases. -/
abbrev Behavior (n : Nat) := Job n → Entry n → Prop

inductive Follows (x : Trace n) (m : Memory) (p : Request) : Moment n → Prop
  | start : Follows x m p .start
  | issued : Follows x m p (.issued x.handle)
  | reads {xs : Probes n} (h : xs <+: x.probes) : Follows x m p (.reads x.handle xs)
  | custody {xs : List Access} (h : Cut m p x.route xs) :
      Follows x m p (.custody x xs Option.none)
  | exit : Follows x m p (.custody x (applyRequest m p x.route).events
      (some (applyRequest m p x.route).answer))

def Path (a : Audit.Batch n) (c : Audit.Terms n) (t : Term n) : Behavior n :=
  fun j r => Follows (choose a c t j) j.mem j.req r.moment ∧
    r = record c.price j.mem r.moment

theorem along (x : Trace n) (m : Memory) (p : Request) {y : Moment n}
    (h : Follows x m p y) :
    y.queries <+: x.probes ∧ Cut m p y.route y.events ∧
    (y.route = x.route ∨ y.route = .refuse) ∧
    (y.reply ≠ Option.none → y.events = (applyRequest m p y.route).events) := by
  cases h with
  | start | issued => exact ⟨List.nil_prefix,List.nil_prefix,.inr rfl,fun e => (e rfl).elim⟩
  | reads k => exact ⟨k,List.nil_prefix,.inr rfl,fun e => (e rfl).elim⟩
  | custody k => exact ⟨List.prefix_rfl,k,.inl rfl,fun e => (e rfl).elim⟩
  | exit => exact ⟨List.prefix_rfl,List.prefix_rfl,.inl rfl,fun _ => rfl⟩

end Catena.Custody
