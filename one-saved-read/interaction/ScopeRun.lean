import ScopePortable

/-! A standalone interpreter. It needs the issued handle, a paid
    Boolean oracle, the price list and current rights. It does not
    receive the hidden position, installation or an audit verdict. -/
namespace Catena.Custody

open Catena.Interaction.Storage Catena.Interaction.Storage.Record

variable {n : Nat} {c : Audit.Terms n} {t : Term n}

abbrev Probes (n : Nat) := List (Fin n × Bool)

def scan (read : Fin n → Bool) : Audit.Tape n → Probes n × Bool
  | [] => ([],true)
  | i :: js =>
    let b := read i
    let r := if b then scan read js else ([],false)
    ((i,b) :: r.1,r.2)

def result (p : Audit.Price n) (z : Fin n)
    (log : Probes n × Bool) (o : Offer) (bs : List UInt8) : Trace n :=
  ⟨z,log.1,log.2,Audit.pay p (log.1.map Prod.fst),
    if log.2 then dispatch o bs else .refuse⟩

def interpret (p : Audit.Price n) (z : Fin n) (read : Fin n → Bool)
    (o : Offer) (bs : List UInt8) : Option (Trace n) :=
  (load z bs).map fun js => result p z (scan read js) o bs

def points (read : Fin n → Bool) (out : Audit.Tape n × Bool) :=
  (out.1.map (fun i => (i,read i)),out.2)

theorem scan_logs (read : Fin n → Bool) (xs : Audit.Tape n) :
    scan read xs = points read (Audit.walk read (Audit.code xs)) := by
  induction xs with
  | nil => rfl
  | cons i js ih =>
    rw [scan,Audit.code,Audit.walk]
    cases e : read i
    · simp [points,e,Audit.walk]
    · simp [points,e,ih]

theorem let_run (c : Audit.Terms n) (w : Audit.Input n) (z : Fin n)
    (out : Audit.Tape n × Bool) (o : Offer) (bs : List UInt8) :
    result c.price z (points (Audit.bit w) out) o bs = trace c w z out (dispatch o bs) := by
  simp [result,trace,points,Function.comp_def]
  rfl

theorem compiled (a : Audit.Batch n) (h : Admitted c t) (b : Fits n)
    (w : Audit.Input n) (o : Offer) :
    interpret c.price (Audit.handle t.plan w.1) (Audit.cell a w) o (emit (normalize t)) =
    some (source a c t w o) := by
  have f := admitted_form h
  have e := (f.exactClass _ _).mp (Audit.handle_mem f w.1)
  unfold interpret source
  rw [load_row b _ f]
  change (some (t.plan (Audit.handle t.plan w.1))).map _ = _
  dsimp only
  rw [← e,Option.map_some,scan_logs,Audit.Geometry.erase a h]
  rw [show Audit.cell a w = Audit.bit w from funext (Audit.bit_law a w)]
  rw [let_run c w,action,fuse]
  rfl

theorem realize (a : Audit.Batch n) (h : Admitted c t) (b : Fits n)
    (w : Audit.Input n) (o : Offer) :
    interpret c.price (Audit.handle t.plan w.1) (Audit.cell a w) o (emit (normalize t)) =
    some (readBack c (normalize t) (admitted_form h) w o) := by
  erw [compiled a h b,recovered,erased a h]

end Catena.Custody
