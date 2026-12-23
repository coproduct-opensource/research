import Elementary

/-! An offline peer receives a credential in an issuer context
    and must decide future requests with no callback to the issuer.
    Only observable behavior is identified. Unissued credential values
    may have arbitrary aliases. Nothing here grants a reusable budget. -/
universe u v
namespace Catena.Universal

variable {C : Frame.{u,v}} {A B D E T X Y Z : C.Obj}

/-- The issuer is a relation. No canonical encoder is provided. -/
structure Channel (A : C.Obj) where
  ticket : C.Obj
  check : Test (ticket ⊠ A)
  issues : ∀ {X : C.Obj}, Test (X ⊠ A) → (X ⟶ ticket) → Prop

def Available (s : Channel A) : Prop :=
  ∀ {X : C.Obj} (p : Test (X ⊠ A)), ∃ c, s.issues p c

def Sound (s : Channel A) : Prop :=
  ∀ {X T : C.Obj} (p : Test (X ⊠ A)) (c : X ⟶ s.ticket), s.issues p c →
    ∀ (x : T ⟶ X) (a : T ⟶ A), s.check.accepts (x ≫ c ⋈ a) → p.accepts (x ⋈ a)

def Complete (s : Channel A) : Prop :=
  ∀ {X T : C.Obj} (p : Test (X ⊠ A)) (c : X ⟶ s.ticket), s.issues p c →
    ∀ (x : T ⟶ X) (a : T ⟶ A), p.accepts (x ⋈ a) → s.check.accepts (x ≫ c ⋈ a)

/-- If all future decisions agree then no permitted continuation can
    distinguish the two deliveries. The request and policy may vary
    together at a common source T. Raw unissued tickets are unconstrained. -/
def Private (s : Channel A) : Prop :=
  ∀ {X Y T : C.Obj} (p : Test (X ⊠ A)) (q : Test (Y ⊠ A))
    (c : X ⟶ s.ticket) (d : Y ⟶ s.ticket), s.issues p c → s.issues q d →
    ∀ (x : T ⟶ X) (y : T ⟶ Y),
      (∀ {U : C.Obj} (u : U ⟶ T) (a : U ⟶ A),
        p.accepts (u ≫ x ⋈ a) ↔ q.accepts (u ≫ y ⋈ a)) →
      ∀ {Z : C.Obj} (observe : s.ticket ⟶ Z),
        (x ≫ c) ≫ observe = (y ≫ d) ≫ observe

structure Secure (s : Channel A) : Prop where
  available : Available s
  sound : Sound s
  complete : Complete s
  privateDelivery : Private s

def Delegates (A : C.Obj) : Prop := ∃ s : Channel A, Secure s

variable {s : Channel A}

theorem exact_gate (h : Secure s) {p : Test (X ⊠ A)} {c : X ⟶ s.ticket}
    (hc : s.issues p c) (x : T ⟶ X) (a : T ⟶ A) :
    s.check.accepts (x ≫ c ⋈ a) ↔ p.accepts (x ⋈ a) :=
  ⟨h.sound p c hc x a,h.complete p c hc x a⟩

/-- Ask the issuer to issue the peer's own check. This projects every
    raw ticket onto the observable part of the credential language. -/
theorem reissue (h : Secure s) {r : s.ticket ⟶ s.ticket} (hr : s.issues s.check r)
    {p : Test (X ⊠ A)} {c : X ⟶ s.ticket} (hc : s.issues p c) : c ≫ r = c := by
  have eq := h.privateDelivery _ _ _ _ hr hc c (C.ident X)
    (fun u a => by rw [C.right]; exact exact_gate h hc u a) (C.ident s.ticket)
  rwa [C.right,C.right,C.left] at eq

theorem reissue_idempotent (h : Secure s) {r : s.ticket ⟶ s.ticket}
    (hr : s.issues s.check r) : r ≫ r = r := reissue h hr hr

theorem secure_power (H : AllMatches C) (h : Secure s) : Nonempty (Power A) := by
  obtain ⟨r,hr⟩ := h.available s.check
  obtain ⟨Q,m,hm,rep⟩ := equalizer H r (C.ident s.ticket)
  have fixed {T : C.Obj} (x : T ⟶ Q) : (x ≫ m) ≫ r = x ≫ m := by
    have w := (rep (x ≫ m)).mpr ⟨x,rfl⟩
    rwa [C.right] at w
  let mem := pull H (extend m A) s.check
  have check {T : C.Obj} (q : T ⟶ Q) (a : T ⟶ A) :
      mem.accepts (q ⋈ a) ↔ s.check.accepts (q ≫ m ⋈ a) := by
    change s.check.accepts ((q ⋈ a) ≫ extend m A) ↔ _
    rw [extend_pair]
  refine ⟨Q,mem,?_,?_⟩
  · intro X P
    obtain ⟨c,hc⟩ := h.available P
    obtain ⟨k,hk⟩ := (rep c).mp (by rw [C.right,reissue h hr hc])
    refine ⟨k,fun x a => ?_⟩
    rw [check,C.assoc,hk]
    exact exact_gate h hc _ _
  · intro X c d same
    have cohere {U : C.Obj} (u : U ⟶ X) (a : U ⟶ A) :
        s.check.accepts (u ≫ c ≫ m ⋈ a) ↔ s.check.accepts (u ≫ d ≫ m ⋈ a) := by
      have e := same u a
      rwa [check,check,C.assoc,C.assoc] at e
    have w := h.privateDelivery _ _ _ _ hr hr (c ≫ m) (d ≫ m) cohere (C.ident s.ticket)
    rw [C.right,C.right,fixed,fixed] at w
    exact hm _ _ w

abbrev issued (p : Power A) : Channel A where
  ticket := p.obj
  check := p.member
  issues {X} r c := ∀ {T : C.Obj} (x : T ⟶ X) (a : T ⟶ A),
    p.member.accepts (x ≫ c ⋈ a) ↔ r.accepts (x ⋈ a)

theorem deploy (p : Power A) : Secure (issued p) := by
  refine ⟨fun R => p.quoteTest R,?_,?_,?_⟩
  · intro X T _ _ h x a
    exact (h x a).mp
  · intro X T _ _ h x a
    exact (h x a).mpr
  · intro X Y T R S c d hc hd x y equivalent Z observe
    have e : x ≫ c = y ≫ d := by
      apply p.ext
      intro U u a
      rw [← C.assoc,← C.assoc]
      exact (hc _ _).trans ((equivalent u a).trans (hd _ _).symm)
    rw [e]

theorem delegation_iff (H : AllMatches C) (A : C.Obj) :
    Delegates A ↔ Nonempty (Power A) := by
  constructor
  · rintro ⟨_,h⟩
    exact secure_power H h
  · rintro ⟨p⟩
    exact ⟨issued p,deploy p⟩

def Offline (C : Frame) := ∀ A : C.Obj, Delegates A

theorem scalar_threshold (H : AllMatches C) :
    Delegates C.empty ↔ Nonempty (Truth C) := by
  rw [delegation_iff H]
  constructor
  · rintro ⟨p⟩
    obtain ⟨o,_⟩ := scalar_truth H p
    exact ⟨o⟩
  · rintro ⟨o⟩
    exact truth_scalar H o

theorem threshold (H : AllMatches C) : Offline C ↔ Elementary C := by
  rw [← powers_iff H]
  exact ⟨fun w a => (delegation_iff H a).mp (w a),fun w a => (delegation_iff H a).mpr (w a)⟩

theorem no_issuer (H : AllMatches C) (missing : ¬ Nonempty (Power A))
    (s : Channel A) (live : Available s) (ok : Sound s) (full : Complete s) :
    ¬ Private s := fun secret => missing (secure_power H (s:=s) ⟨live,ok,full,secret⟩)

theorem no_realization (H : AllMatches C) (missing : ¬ Elementary C) :
    ¬ Offline C := fun candidate => missing ((threshold H).mp candidate)

end Catena.Universal
