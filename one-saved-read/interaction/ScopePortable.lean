import ScopeWords

/-! Bytecode CA1. The four dispatch cells, indexed by live rights in
    00 01 10 11 order, precede the ordered paid instructions. The
    evaluator is defined on issued inputs, after authenticating bytes. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {c : Audit.Terms n} {s t : Term n}

def opcode (r : Route) := (code r).toUInt8

def emit (u : Signature n) : List UInt8 :=
  67 :: 65 :: 1 :: n.toUInt8 ::
  opcode (pick (both none u.rights)) ::
  opcode (pick (both ⟨false,true⟩ u.rights)) ::
  opcode (pick (both ⟨true,false⟩ u.rights)) ::
  opcode (pick (both all u.rights)) ::
  payload u.plan

def dispatch (o : Offer) : List UInt8 → Route
  | _ :: _ :: _ :: _ :: a :: b :: x :: y :: _ =>
    parse (if o.share then (if o.copy then y else x) else (if o.copy then b else a)).toUInt32
  | _ => .refuse

def load (z : Fin n) (bs : List UInt8) := fetch n z.val (bs.drop 8)

theorem action (u : Signature n) (o : Offer) :
    dispatch o (emit u) = pick (both o u.rights) := by
  have read_code (q) : parse (opcode q).toUInt32 = q := by cases q <;> rfl
  rcases o with ⟨x,y⟩
  cases x <;> cases y <;> exact read_code _

theorem load_row (h : Fits n) (u : Signature n) (k : Audit.Form u.plan) (z : Fin n) :
    load z (emit u) = some (u.plan z) :=
  found h _ k _

theorem bytes_injective (h : Fits n) (u v : Signature n)
    (a : Audit.Form u.plan) (b : Audit.Form v.plan) :
    emit u = emit v ↔ u = v := by
  constructor
  · intro eq
    apply injective_signature
    · exact funext fun z => Option.some.inj
        ((load_row h u a z).symm.trans ((congrArg (load z) eq).trans (load_row h v b z)))
    · exact (restrictions_detect _ _).mp fun o =>
        (action u o).symm.trans ((congrArg (dispatch o) eq).trans (action v o))
  · exact congrArg _

theorem canonical (a : Audit.Batch n) (i : Fin n) (b : Fits n)
    (h : Admitted c s) (k : Admitted c t) :
    (Equal a c s t ↔ Universal.Calls.Isomorphic (normal h) (normal k)) ∧
    (Universal.Calls.Isomorphic (normal h) (normal k) ↔ emit (normalize s) = emit (normalize t)) :=
  ⟨full_abstraction a i h k,(faithful _ _ _ _ i).trans (bytes_injective b _ _ (admitted_form h) (admitted_form k)).symm⟩

theorem unique_executable (a : Audit.Batch n) (i : Fin n) (b : Fits n) (h : Admitted c t) :
    ∃ bs, (∃ s, Admitted c s ∧ Equal a c t s ∧ emit (normalize s) = bs) ∧
      ∀ s, Admitted c s → (Equal a c t s ↔ emit (normalize s) = bs) := by
  refine ⟨_,⟨t,h,fun _ _ => rfl,rfl⟩,?_⟩
  intro u k
  have e := canonical a i b h k
  exact (e.1.trans e.2).trans eq_comm

end Catena.Custody
