import ReviewLaw

/-! Finite adaptive implementations. A desk privately selects any enabled
    decision tree for a handle. Both response laws follow by induction. -/
namespace Catena.Audit

inductive Tree (n : Nat) where
  | endWith (answer : Bool)
  | ask (index : Fin n) (next : Bool → Tree n)

variable {n : Nat}

def walk (read : Fin n → Bool) : Tree n → Tape n × Bool
  | .endWith b => ([],b)
  | .ask i k =>
      let r := walk read (k (read i))
      (i :: r.1,r.2)

theorem actual (a : Batch n) (w : Input n) (t : Tree n) :
    walk (cell a w) t = walk (bit w) t :=
  congrArg (fun read => walk read t) (funext (bit_law a w))

theorem repeat_walk (t : Tree n) (w v : Input n)
    (e : Agree w v (walk (bit w) t).1) : walk (bit w) t = walk (bit v) t := by
  induction t with
  | endWith _ => rfl
  | ask i k ih =>
    have at_i : bit w i = bit v i := e _ List.mem_cons_self
    have sub := ih (bit w i) (fun j m => e j (List.mem_cons_of_mem i m))
    simp only [walk,← at_i,sub]

theorem next_walk (t : Tree n) {w v : Input n} {xs ys : Tape n} {j : Fin n}
    (s : (walk (bit w) t).1 = xs ++ j :: ys) (e : Agree w v xs) :
    ∃ zs, (walk (bit v) t).1 = xs ++ j :: zs := by
  induction t generalizing xs with
  | endWith _ => cases xs <;> contradiction
  | ask i k ih =>
    cases xs with
    | nil =>
      have m := (List.cons.inj s).1
      subst j
      exact ⟨_,rfl⟩
    | cons l xs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj s
      have at_i := e i List.mem_cons_self
      obtain ⟨zs,z⟩ := ih (bit w i) rest (fun q m => e q (List.mem_cons_of_mem i m))
      exact ⟨zs,by simp only [walk,← at_i,z,List.cons_append]⟩

structure Player (n : Nat) where
  Handle : Type
  eq : DecidableEq Handle
  give : Fin n → Handle
  allow : Handle → Tree n → Prop
  ready : ∀ p, ∃ t, allow (give p) t

def play (s : Player n) : Desk n where
  Handle := s.Handle
  eq := s.eq
  give := s.give
  run w xs y := ∃ t, s.allow (s.give w.1) t ∧ walk (bit w) t = (xs,y)
  returns w := by
    obtain ⟨t,k⟩ := s.ready w.1
    exact ⟨_,_,t,k,rfl⟩
  replay := by
    rintro w v xs y ⟨t,k,f⟩ e a
    refine ⟨t,e ▸ k,?_⟩
    exact (repeat_walk t w v (by rw [f]; exact a)).symm.trans f
  resume := by
    rintro w v xs j ys y ⟨t,k,f⟩ e a
    obtain ⟨zs,h⟩ := next_walk t (congrArg Prod.fst f) a
    exact ⟨zs,(walk (bit v) t).2,t,e ▸ k,Prod.ext h rfl⟩

end Catena.Audit
