import Std

/-- The two normalized coordinates at one terminal. -/
abbrev BitPair := Bool × Bool

def tau (x : BitPair) : BitPair := (x.1, xor x.1 x.2)

def fork (x y : BitPair) : BitPair :=
  (xor x.2 (xor y.1 y.2), xor x.1 y.2)

theorem tau_involutive (x : BitPair) : tau (tau x) = x := by
  rcases x with ⟨p,v⟩
  cases p <;> cases v <;> decide

theorem scalar_pair
    (x y : BitPair)
    (h₁ : (fork x y).1 = false)
    (h₂ : (fork (tau x) y).1 = false)
    (h₃ : (fork x (tau y)).1 = false) :
    x.1 = false ∧ y.1 = false ∧ x.2 = y.2 := by
  rcases x with ⟨p,v⟩
  rcases y with ⟨q,w⟩
  cases p <;> cases v <;> cases q <;> cases w <;>
    simp_all [fork, tau, xor]

inductive Tree where
  | leaf (on : Bool)
  | node (l r : Tree)

def Mem (x : BitPair) : Tree → Prop
  | .leaf b => x = (false, b)
  | .node l r =>
      ∃ a b, Mem a l ∧ Mem b r ∧ (x = fork a b ∨ x = tau (fork a b))

theorem nonempty (t : Tree) : ∃ x, Mem x t := by
  induction t with
  | leaf b => exact ⟨(false,b), rfl⟩
  | node l r ihl ihr =>
    obtain ⟨a, h₁⟩ := ihl
    obtain ⟨b, h₂⟩ := ihr
    exact ⟨fork a b,a,b,h₁,h₂,Or.inl rfl⟩

theorem tau_mem {t : Tree} {x : BitPair} (h : Mem x t) : Mem (tau x) t := by
  cases t with
  | leaf b =>
    change x = (false,b) at h
    subst x
    cases b <;> rfl
  | node l r =>
    obtain ⟨a,b,ha,hb,h⟩ := h
    cases h with
    | inl h => exact ⟨a,b,ha,hb,Or.inr (congrArg tau h)⟩
    | inr h => exact ⟨a,b,ha,hb,Or.inl ((congrArg tau h).trans (tau_involutive _))⟩

def AllLeaf (b : Bool) : Tree → Prop
  | .leaf c => b = c
  | .node l r => AllLeaf b l ∧ AllLeaf b r

theorem allLeaf_scalar {t : Tree} {b : Bool} (h : AllLeaf b t) :
    ∀ x, Mem x t → x = (false,b) := by
  induction t with
  | leaf c =>
    intro x hx
    change b = c at h
    exact hx.trans (congrArg (Prod.mk false) h.symm)
  | node l r ihl ihr =>
    rintro x ⟨a,c,ha,hc,hx⟩
    have h₁ := ihl h.1 a ha
    have h₂ := ihr h.2 c hc
    subst a
    subst c
    cases b <;> cases hx <;> rename_i hx <;> exact hx

theorem scalar_const_iff (t : Tree) :
    (∀ x, Mem x t → x.1 = false) ↔ ∃ b, AllLeaf b t := by
  constructor
  · intro h
    induction t with
    | leaf b => exact ⟨b,rfl⟩
    | node l r ihl ihr =>
      obtain ⟨a₀,ha₀⟩ := nonempty l
      obtain ⟨b₀,hb₀⟩ := nonempty r
      have H (a b : BitPair) (ha : Mem a l) (hb : Mem b r) :=
        scalar_pair a b
          (h _ ⟨a,b,ha,hb,Or.inl rfl⟩)
          (h _ ⟨tau a,b,tau_mem ha,hb,Or.inl rfl⟩)
          (h _ ⟨a,tau b,ha,tau_mem hb,Or.inl rfl⟩)
      obtain ⟨i,hi⟩ := ihl (fun a ha => (H a b₀ ha hb₀).1)
      obtain ⟨j,hj⟩ := ihr (fun b hb => (H a₀ b ha₀ hb).2.1)
      have hij : i = j := by
        have a := congrArg Prod.snd (allLeaf_scalar hi a₀ ha₀)
        have b := congrArg Prod.snd (allLeaf_scalar hj b₀ hb₀)
        exact a.symm.trans ((H a₀ b₀ ha₀ hb₀).2.2.trans b)
      exact ⟨i,hi,hij ▸ hj⟩
  · rintro ⟨b,hb⟩ x hx
    exact congrArg Prod.fst (allLeaf_scalar hb x hx)

theorem mixed_attains_nonstem (t : Tree)
    (h : ¬∃ b, AllLeaf b t) :
    Mem (true,false) t ∧ Mem (true,true) t := by
  classical
  have he : ¬ ∀ x, Mem x t → x.1 = false := by
    intro hc
    exact h ((scalar_const_iff t).mp hc)
  have witness : ∃ x, Mem x t ∧ x.1 ≠ false := by
    apply Classical.byContradiction
    intro hn
    apply he
    intro x hx
    cases hₓ : x.1 with
    | false => exact rfl
    | true => exact False.elim (hn ⟨x,hx,by simp [hₓ]⟩)
  obtain ⟨⟨p,v⟩,hm,hp⟩ := witness
  cases p with
  | false => exact False.elim (hp rfl)
  | true =>
    cases v with
    | false => exact ⟨hm,tau_mem hm⟩
    | true => exact ⟨tau_mem hm,hm⟩

#print axioms mixed_attains_nonstem
