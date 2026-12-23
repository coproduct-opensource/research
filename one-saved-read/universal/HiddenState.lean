import TableLimits

/-! A service can hide an extra pointed register from both
    observations. Every lookup still runs, but ordinary currying
    would have to select between two different hidden updates. -/
namespace Catena.Universal.Views.Formats

open Finite
variable {A B D X Y H : Site} {K : Kit}

structure More where
  format : Site
  state : Catalogue
  zero : state.val

structure Run (X Y : More) where
  seen : Move X.format Y.format
  next : X.state.val → Y.state.val
  idle : next X.zero = Y.zero

def extra : Frame where
  Obj := More
  Term := Run
  ident _ := ⟨model.ident _,id,rfl⟩
  comp f g := ⟨model.comp f.seen g.seen,fun x => g.next (f.next x),
    (congrArg g.next f.idle).trans g.idle⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  empty := ⟨unit,done,()⟩
  forget _ := ⟨model.forget _,fun _ => (),rfl⟩
  trivial r := by
    cases r with
    | mk m n _ => cases m; rfl
  joint a b := ⟨pair a.format b.format,both a.state b.state,(a.zero,b.zero)⟩
  first _ _ := ⟨model.first _ _,Prod.fst,rfl⟩
  second _ _ := ⟨model.second _ _,Prod.snd,rfl⟩
  pack f g := ⟨model.pack f.seen g.seen,fun i => (f.next i,g.next i),Prod.ext f.idle g.idle⟩
  take₁ _ _ := rfl
  take₂ _ _ := rfl
  rebuild _ := rfl

def masked : Display extra all where
  form X := ⟨X.format,trivial⟩
  observe r := r.seen
  unitProgram _ := rfl
  link _ _ := rfl

def moreBit : More := ⟨unit,bit,false⟩

theorem no_space : ¬Nonempty (Space (C:=extra) moreBit moreBit) := by
  rintro ⟨s⟩
  let a := extra.second extra.empty moreBit
  let b : Run (extra.joint extra.empty moreBit) moreBit :=
    ⟨a.seen,fun _ => false,rfl⟩
  obtain ⟨x,p,_⟩ := s.curry (X:=extra.empty) a
  obtain ⟨y,q,_⟩ := s.curry (X:=extra.empty) b
  have e : x.next () = y.next () := x.idle.trans y.idle.symm
  have h := congrArg (fun z : Run (extra.joint extra.empty moreBit) moreBit =>
    z.next ((),true)) p
  have k := congrArg (fun z : Run (extra.joint extra.empty moreBit) moreBit =>
    z.next ((),true)) q
  exact Bool.noConfusion (h.symm.trans
    ((congrArg (fun i => s.eval.next (i,true)) e).trans k))

theorem omit_detection :
    masked.Programs ∧ masked.Covers ∧ ¬masked.Detects ∧
      Reconcile all ∧ Private all ∧ ¬Elementary extra := by
  have p : masked.Programs := by
    intro X Y rows f g e
    have law := (table_language (X:=X.format) (Y:=Y.format) f g).mp ⟨rows,e⟩
    exact ⟨⟨⟨f,g,law⟩,fun _ => Y.zero,rfl⟩,rfl,rfl⟩
  have c : masked.Covers := fun X => ⟨⟨X.val,done,()⟩,⟨Comparison.identity _⟩⟩
  have n : ¬Elementary extra := fun h => no_space (h.closed moreBit moreBit)
  refine ⟨p,c,?_,above.2.2.2.1,above.2.2.1,n⟩
  intro d
  let q : Presenter extra all := ⟨masked,d,c,p⟩
  exact n ((requirements q trivial).2.mpr ⟨above.2.2.2.1,Or.inr above.2.2.1⟩)

end Catena.Universal.Views.Formats
