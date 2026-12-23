import ScopeWithdrawal

/-! Receipt fields use little-endian 32-bit words. Natural fields
    use a byte per complete group of 255 and one remainder byte.
    Every repeated field has a length. No tariff is narrowed. -/
set_option backward.match.sparseCases false
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {t : Term n} {a : Audit.Batch n} {c : Audit.Terms n}
variable {j : Job n} {r : Entry n} {m : Memory} {p : Request} {q : Route} {xs : List Access}

open Catena.Tape
open Catena.Interaction.Relay.Guard (le32)

def pushNat (n : Nat) (rest : Bytes) :=
  List.replicate (n / 255) (255 : UInt8) ++ (n % 255).toUInt8 :: rest

def readNat : Bytes → Option (Nat × Bytes)
  | [] => Option.none
  | b :: bs =>
    if b = 255 then (readNat bs).map (fun x => (255 + x.1,x.2))
    else some (b.toNat,bs)

theorem readGroups (i r : Nat) (h : r < 255) (bs : Bytes) :
    readNat (List.replicate i 255 ++ r.toUInt8 :: bs) = some (r + 255*i,bs) := by
  induction i with
  | zero =>
    have k := byte (Nat.lt_succ_of_lt h)
    have ne : r.toUInt8 ≠ 255 := by
      intro e
      exact (Nat.ne_of_lt h) (k.symm.trans (congrArg UInt8.toNat e))
    rw [List.replicate_zero,List.nil_append,readNat,ite_eq_right ne,k,Nat.mul_zero,Nat.add_zero]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,readNat,ite_eq_left rfl,ih,Option.map_some,
      Nat.mul_succ,Nat.add_comm 255 (r+255*i),Nat.add_assoc]

def variableNat : Codec Nat where
  push := pushNat
  read := readNat
  round x bs := by
    rw [pushNat,readGroups _ _ (Nat.mod_lt _ (by decide)),Nat.mod_add_div]

variable {A B : Type}

def convert (c : Codec A) (out : A → B) (back : B → A)
    (h : ∀ b, out (back b) = b) : Codec B where
  push x := c.push (back x)
  read bs := (c.read bs).map fun p => (out p.1,p.2)
  round x bs := by simp only [Codec.round,Option.map_some,h]

def subset (c : Codec A) (out : A → Option B) (back : B → A)
    (h : ∀ b, out (back b) = some b) : Codec B where
  push x := c.push (back x)
  read bs := do
    let (x,rest) ← c.read bs
    let y ← out x
    return (y,rest)
  round x bs := by simp only [Codec.round,Option.bind_eq_bind,Option.bind_some,h,pure,Pure.pure]

def optional (c : Codec A) : Codec (Option A) where
  push
    | Option.none,bs => 0 :: bs
    | some v,bs => 1 :: c.push v bs
  read
    | 0 :: bs => some (Option.none,bs)
    | 1 :: bs => (c.read bs).map fun p => (some p.1,p.2)
    | _ => Option.none
  round x bs := by cases x <;> simp [Codec.round]

def readMany (c : Codec A) : Nat → Bytes → Option (List A × Bytes)
  | 0,bs => some ([],bs)
  | k+1,bs => do
    let (v,tail) ← c.read bs
    let (xs,rest) ← readMany c k tail
    return (v :: xs,rest)

theorem readCount (c : Codec A) (xs : List A) (bs : Bytes) :
    readMany c xs.length (xs.foldr c.push bs) = some (xs,bs) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons,List.foldr_cons,readMany,Codec.round,Option.bind_eq_bind,
      Option.bind_some,ih,pure,Pure.pure]

def chunk (c : Codec A) : Codec (List A) where
  push xs bs := variableNat.push xs.length (xs.foldr c.push bs)
  read bs := do
    let (n,tail) ← variableNat.read bs
    readMany c n tail
  round xs bs := by
    simp only [Codec.round,Option.bind_eq_bind,Option.bind_some,readCount]

end Catena.Custody
