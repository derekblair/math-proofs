import MathProofs.HasseJump.PairLift

/-! # Lifting a deletion set to stars

Use the leaf characterization of forests. Distances are witnessed by walks
padded with equality steps, all of whose vertices survive deletion.
-/
namespace HasseJump
open Finset HasseTreedepth Relation
variable {V : Type*}

/-- Each surviving vertex belongs to a star with a designated surviving centre.
Isolated vertices are their own centres. -/
structure StarDeletion (G : V → V → Prop) (A : Finset V) where
  center : V → V
  survives : ∀ x, x ∉ A → center x ∉ A
  fixed : ∀ x, x ∉ A → center (center x) = center x
  spoke : ∀ x, x ∉ A → x ≠ center x → G x (center x)
  edge : ∀ x y, x ∉ A → y ∉ A → G x y →
    center x = center y ∧ (x = center x ∨ y = center y)

def surviving (G : V → V → Prop) (A : Finset V) (x y : V) :=
  x ∉ A ∧ y ∉ A ∧ G x y

def ForestAfter (G : V → V → Prop) (A : Finset V) :=
  ∀ s : Finset V, s.Nonempty → (∀ x ∈ s, x ∉ A) →
    ∃ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G x y → G x z → y = z

def FiveAfter (G : V → V → Prop) (A : Finset V) :=
  ∀ x y, x ∉ A → y ∉ A → ReflTransGen (surviving G A) x y →
    ∃ a b c d, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ d ∉ A ∧
      (x = a ∨ G x a) ∧ (a = b ∨ G a b) ∧ (b = c ∨ G b c) ∧
      (c = d ∨ G c d) ∧ (d = y ∨ G d y)

variable {lt : V → V → Prop} {A : Finset V}

private abbrev lifted (lt : V → V → Prop) := HasseAdj (LiftRel (Covers lt))

private theorem copies_adj {x y : Node V} :
    lifted lt x y ↔
      (x.2 = false ∧ y.2 = true ∧ (x.1 = y.1 ∨ Covers lt x.1 y.1)) ∨
      (y.2 = false ∧ x.2 = true ∧ (y.1 = x.1 ∨ Covers lt y.1 x.1)) := by
  simp only [lifted, HasseAdj, covers_lift, LiftRel]

private theorem private_step (x : V) (i j : Bool) :
    (x,i) = (x,j) ∨ lifted lt (x,i) (x,j) := by
  cases i <;> cases j <;> simp [copies_adj]

private theorem near_center (D : StarDeletion (HasseAdj lt) A) (x : Node V) (hx : x.1 ∉ A) :
    ∃ i j : Bool, (x = (x.1,i) ∨ lifted lt x (x.1,i)) ∧
      ((x.1,i) = (D.center x.1,j) ∨ lifted lt (x.1,i) (D.center x.1,j)) := by
  rcases x with ⟨x,b⟩
  by_cases e : x = D.center x
  · exact ⟨b,b,Or.inl rfl,Or.inl (congrArg (fun a => (a,b)) e)⟩
  rcases D.spoke x hx e with h | h
  · exact ⟨false,true,private_step x b _,Or.inr (copies_adj.mpr
      (Or.inl ⟨rfl,rfl,Or.inr h⟩))⟩
  · exact ⟨true,false,private_step x b _,Or.inr (copies_adj.mpr
      (Or.inr ⟨rfl,rfl,Or.inr h⟩))⟩

private theorem swap_step {x y : Node V} (h : x = y ∨ lifted lt x y) :
    y = x ∨ lifted lt y x := h.imp Eq.symm Or.symm

private theorem away {x : Node V} :
    x ∉ A ×ˢ (univ : Finset Bool) ↔ x.1 ∉ A := by simp

theorem five_lift (D : StarDeletion (HasseAdj lt) A) :
    FiveAfter (HasseAdj (LiftRel (Covers lt))) (A ×ˢ univ) := by
  intro x y hx hy path
  have e : D.center x.1 = D.center y.1 := by
    clear hy
    induction path with
    | refl => rfl
    | @tail u v _ h ih =>
      apply ih.trans
      have step := D.edge u.1 v.1 (away.mp h.1) (away.mp h.2.1)
      rcases copies_adj.mp h.2.2 with ⟨_,_,e|c⟩ | ⟨_,_,e|c⟩
      · rw [e]
      · exact (step (Or.inl c)).1
      · rw [e]
      · exact (step (Or.inr c)).1
  obtain ⟨i,j,h₁,h₂⟩ := near_center D x (away.mp hx)
  obtain ⟨k,l,h₅,h₄⟩ := near_center D y (away.mp hy)
  refine ⟨(x.1,i),(D.center x.1,j),(D.center y.1,l),(y.1,k),away.mpr ((away (x := x)).mp hx),
    away.mpr (D.survives _ (away.mp hx)),away.mpr (D.survives _ (away.mp hy)),
    away.mpr ((away (x := y)).mp hy),h₁,h₂,?_,swap_step h₄,swap_step h₅⟩
  rw [e]
  exact private_step _ _ _

private theorem other_center (D : StarDeletion (HasseAdj lt) A)
    {x y : Node V} (hx : x.1 ∉ A) (hy : y.1 ∉ A) (h : lifted lt x y)
    (nx : x.1 ≠ D.center x.1) (ne : x.1 ≠ y.1) :
    y.1 = D.center x.1 ∧
      ((x.2 = false ∧ Covers lt x.1 y.1) ∨ (x.2 = true ∧ Covers lt y.1 x.1)) := by
  have step := D.edge _ _ hx hy
  rcases copies_adj.mp h with ⟨b,_,e|c⟩ | ⟨_,b,e|c⟩
  · contradiction
  · obtain ⟨a,r⟩ := step (Or.inl c)
    exact ⟨(r.resolve_left nx).trans a.symm, Or.inl ⟨b,c⟩⟩
  · exact absurd e.symm ne
  · obtain ⟨a,r⟩ := step (Or.inr c)
    exact ⟨(r.resolve_left nx).trans a.symm, Or.inr ⟨b,c⟩⟩

theorem forest_lift [IsStrictOrder V lt] (D : StarDeletion (HasseAdj lt) A) :
    ForestAfter (HasseAdj (LiftRel (Covers lt))) (A ×ˢ univ) := by
  classical
  intro s hs ok
  have live (x) (h : x ∈ s) := away.mp (ok x h)
  have uniq (x y z : Node V) (a : lifted lt x y) (b : lifted lt x z)
      (e : y.1 = z.1) : y = z := by
    apply Prod.ext e
    rw [copies_adj] at a b
    grind
  by_contra bad
  have external (x) (hx : x ∈ s) : ∃ y ∈ s, lifted lt x y ∧ x.1 ≠ y.1 := by
    by_contra! no
    exact bad ⟨x,hx,fun y hy z hz a b =>
      uniq x y z a b ((no y hy a).symm.trans (no z hz b))⟩
  have inner (x) (hx : x ∈ s) (nx : x.1 ≠ D.center x.1) :
      (x.2 = false ∧ Covers lt x.1 (D.center x.1)) ∨
      (x.2 = true ∧ Covers lt (D.center x.1) x.1) := by
    obtain ⟨y,hy,a,ne⟩ := external x hx
    obtain ⟨e,r⟩ := other_center D (live x hx) (live y hy) a nx ne
    rwa [e] at r
  have leaf (x) (hx : x ∈ s) (nx : x.1 ≠ D.center x.1) (y) (hy : y ∈ s)
      (a : lifted lt x y) : y.1 = D.center x.1 := by
    by_cases ne : x.1 = y.1
    · have i := inner x hx nx
      have j := inner y hy (by rwa [← ne])
      rw [← ne] at j
      have asym : Covers lt x.1 (D.center x.1) → ¬ Covers lt (D.center x.1) x.1 :=
        fun p q => asymm_of lt p.1 q.1
      rw [copies_adj] at a
      grind
    · exact (other_center D (live _ hx) (live _ hy) a nx ne).1
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,h,ne⟩ := external x hx
  have existsLeaf : ∃ z ∈ s, z.1 ≠ D.center z.1 := by
    by_cases nx : x.1 = D.center x.1
    · refine ⟨y,hy,fun ny => ne (nx.trans (Eq.trans ?_ ny.symm))⟩
      apply (D.edge _ _ (live x hx) (live y hy) _).1
      rcases copies_adj.mp h with ⟨_,_,e|c⟩ | ⟨_,_,e|c⟩
      · contradiction
      · exact Or.inl c
      · exact absurd e.symm ne
      · exact Or.inr c
    · exact ⟨x,hx,nx⟩
  obtain ⟨z,hz,nz⟩ := existsLeaf
  exact bad ⟨z,hz,fun u hu v hv a b =>
    uniq z u v a b ((leaf z hz nz u hu a).trans (leaf z hz nz v hv b).symm)⟩

/-- Delete both copies of each supplied modulator vertex. -/
theorem star_modulator_lift [IsStrictOrder V lt] (D : StarDeletion (HasseAdj lt) A) :
    let B := A ×ˢ (univ : Finset Bool)
    B.card = 2 * A.card ∧ ForestAfter (HasseAdj (LiftRel (Covers lt))) B ∧
      FiveAfter (HasseAdj (LiftRel (Covers lt))) B := by
  exact ⟨by simp [card_product, Nat.mul_comm], forest_lift D, five_lift D⟩

end HasseJump
