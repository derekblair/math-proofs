import MathProofs.PrototypeMotifs.Layout

namespace PrototypeMotifs
open Finset
variable {B V : Type} [DecidableEq V] {A O : Fields V} {w d : ℕ}

def Fan (A : Fields V) (d : ℕ) := ∀ x, (A x).card ≤ d

def compose (A O : Fields V) : Fields V := fun x => (A x).biUnion O

theorem spread_card {s : Finset V} (h : Fan O d) : (s.biUnion O).card ≤ s.card * d :=
  card_biUnion_le.trans (by simpa using sum_le_sum (s := s) (fun i _ => h i))

theorem Fan.compose {b : ℕ} (a : Fan A b) (h : Fan O d) :
    Fan (PrototypeMotifs.compose A O) (b*d) :=
  fun x => (spread_card h).trans (Nat.mul_le_mul_right _ (a x))

namespace Layout
variable (L : Layout B V) (O : Fields V)

/-- When moving a coordinate to every bag containing one of its
preimages, the new footprint is a union of subtrees each intersecting
the original one. -/
def spread (t : V → V) (self : ∀ x, x ∈ O x)
    (reach : ∀ x y, y ∈ O x → ∃ b, x ∈ L.bag b ∧ y ∈ L.bag b)
    (mem : ∀ y, y ∈ O (t y))
    (best : ∀ y x, y ∈ O x → L.depth (L.top (t y)) ≤ L.depth (L.top x)) :
    Layout B V where
  toTree := L.toTree
  bag b := (L.bag b).biUnion O
  top y := L.top (t y)
  covers y := mem_biUnion.mpr ⟨t y,L.covers _,mem y⟩
  highest := by
    intro b y h
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp h
    obtain ⟨i,a,b'⟩ := reach (t y) y (mem y)
    obtain ⟨j,u,v⟩ := reach x y e
    have l := L.chain (L.highest a) (L.highest b') (best y y (self y))
    have r := L.trans l (L.highest v)
    exact L.trans (L.chain r (L.highest u) (best y x e)) (L.highest hx)
  path := by
    intro b i y h lo hi
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp h
    obtain ⟨j,u,v⟩ := reach x y e
    obtain ⟨k,p,q⟩ := reach (t y) y (mem y)
    by_cases a : L.depth (L.top x) ≤ L.depth b
    · exact mem_biUnion.mpr ⟨x,L.path hx (L.chain (L.highest hx) hi a) hi,e⟩
    have s := L.trans (L.chain hi (L.highest hx) (le_of_not_ge a)) (L.highest u)
    by_cases z : L.depth (L.top y) ≤ L.depth b
    · exact mem_biUnion.mpr ⟨y,L.path v (L.chain (L.highest v) s z) s,self y⟩
    have m := L.trans (L.chain s (L.highest v) (le_of_not_ge z)) (L.highest q)
    exact mem_biUnion.mpr ⟨t y,L.path p lo m,mem y⟩

end Layout

theorem Width.compose [Fintype V] (h : Width A w) (a : Fan O d)
    (s : ∀ x, x ∈ O x) (e : ∀ x y, y ∈ O x → Co A x y) :
    Width (PrototypeMotifs.compose A O) (w*d) := by
  obtain ⟨B,n,L,c,b⟩ := h
  have m (y : V) : ∃ x, y ∈ O x ∧ ∀ z, y ∈ O z → L.depth (L.top x) ≤ L.depth (L.top z) := by
    obtain ⟨x,u,v⟩ := exists_min_image (univ.filter fun x => y ∈ O x)
      (fun x => L.depth (L.top x)) ⟨y,mem_filter.mpr ⟨mem_univ _, s y⟩⟩
    exact ⟨x,(mem_filter.mp u).2,fun z hz => v z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose t ht mt using m
  refine ⟨B,n,L.spread O t s (fun x y p => c (e x y p)) ht mt,?_,
    fun i => (spread_card a).trans (Nat.mul_le_mul_right _ (b i))⟩
  rintro x y ⟨z,p,q⟩
  obtain ⟨i,l⟩ := L.clique c z
  have k : PrototypeMotifs.compose A O z ⊆ (L.bag i).biUnion O := by
    intro u hu
    obtain ⟨v,f,g⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨v,l f,g⟩
  exact ⟨i,k p,k q⟩

end PrototypeMotifs
