import MathProofs.HasseJump.BagLeafLayoutParts
import MathProofs.HasseJump.BagLeafLayoutPull
import MathProofs.HasseJump.BagDetourCandidate

/-! # Terminal pieces and expensive edges

A different almost-clique separator may certify each opposite pair of
names. Its surviving image still separates the pair. Shrinking that
image gives an eligible cut, contradicting exhaustion of the split rule.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Select Guide Improve

variable {n k a m : ℕ} {G H J : Fin n → Fin n → Bool} {U B S : Area n}
  {f : Fin n → Fin n} {x y : Fin n} {g : GuideTree n}

def Exhausted (H : Fin n → Fin n → Bool) (U : Area n) : Prop :=
  ∀ X E, ¬ Eligible H U X E

theorem two_parts (sym : ∀ i j, H i j = H j i) (h : Minimal H U S) :
    2 ≤ (fullParts H U S).card := by
  obtain ⟨_,i,mi,j,mj,ne,no,full⟩ := h
  have part (v : Fin n) (mv : v ∈ U \ S) (touch : ∀ z ∈ S, Link H (U \ S) v z) :
      liveSide H (U \ S) v ∈ fullParts H U S :=
    mem_filter.mpr ⟨mem_image.mpr ⟨v,mv,rfl⟩,fun z mz => (touches_iff sym mv).mpr (touch z mz)⟩
  refine one_lt_card.mpr ⟨_,part i mi (fun z mz => (full z mz).1),
    _,part j mj (fun z mz => (full z mz).2),?_⟩
  intro eq
  have h : j ∈ liveSide H (U \ S) i := eq.symm ▸ (mem_liveSide mj).mpr ⟨mj,.inl rfl⟩
  exact no (((mem_liveSide mi).mp h).2.resolve_left ne.symm)

theorem Exhausted.path (stop : Exhausted H U) (sym : ∀ i j, H i j = H j i)
    (h : Almost H S) (sub : S ⊆ U) (mx : x ∈ U \ S) (my : y ∈ U \ S) (ne : x ≠ y) :
    Link H (U \ S) x y := by
  by_contra no
  obtain ⟨T,t,cut,_⟩ := Detour.shrink sym sub mx my ne no
  obtain ⟨E,e,size,cl⟩ := h.restrict t
  exact stop T E ⟨t.trans sub,e,cl,(max_le (by omega) (by omega)).trans (two_parts sym cut)⟩

theorem Projection.crossing (p : Projection G H U f) (stop : Exhausted H U)
    (sym : ∀ i j, G i j = G j i) (symH : ∀ i j, H i j = H j i)
    (h : Almost G S) (mx : f x ∈ U \ S.image f) (my : f y ∈ U \ S.image f)
    (ne : f x ≠ f y) : Link G (univ \ S) x y := by
  have eq : U \ (U ∩ S.image f) = U \ S.image f := by
    ext u
    simp only [mem_sdiff,mem_inter]
    tauto
  apply p.pullLink sym mx my rfl rfl
  rw [← eq]
  exact stop.path symH (p.almost h) inter_subset_left (eq.symm ▸ mx) (eq.symm ▸ my) ne

/-- The separating subset of the original adhesion may depend on the pair. -/
def Screen (J : Fin n → Fin n → Bool) (B : Area n) (g : GuideTree n) : Prop :=
  ∀ x ∈ g.names, x ∉ B → ∀ y ∉ g.names, ∃ S ⊆ B ∩ g.names,
    Almost J S ∧ ¬ Link J (univ \ S) x y

def Screened (G J : Fin n → Fin n → Bool) (a : ℕ) : GuideTree n → Prop
  | .tip _ => True
  | .fork B l r =>
      (a < toll G B l → Screen J B l) ∧ (a < toll G B r → Screen J B r) ∧
        Screened G J a l ∧ Screened G J a r

theorem Screen.whole (h : Screen J B g) (p : Projection J H U f) (stop : Exhausted H U)
    (sym : ∀ i j, J i j = J j i) (symH : ∀ i j, H i j = H j i) :
    U ∩ g.names.image f ⊆ B.image f ∨ U ⊆ g.names.image f := by
  by_cases all : U ⊆ g.names.image f
  · exact .inr all
  obtain ⟨y,uy,off⟩ := not_subset.mp all
  have fy := p.fixed y uy
  have out : y ∉ g.names := fun m => off (mem_image.mpr ⟨y,m,fy⟩)
  left
  intro v mv
  obtain ⟨u,i⟩ := mem_inter.mp mv
  obtain ⟨x,mx,rfl⟩ := mem_image.mp i
  by_contra missing
  have away : x ∉ B := fun m => missing (mem_image_of_mem _ m)
  obtain ⟨S,sub,cl,blocked⟩ := h x mx away y out
  apply blocked
  have xi : f x ∈ U \ S.image f :=
    mem_sdiff.mpr ⟨u,fun hit => missing (image_subset_image (sub.trans inter_subset_left) hit)⟩
  have yi : f y ∈ U \ S.image f := by
    rw [fy]
    exact mem_sdiff.mpr ⟨uy,fun hit => off (image_subset_image (sub.trans inter_subset_right) hit)⟩
  exact p.crossing stop sym symH cl xi yi (fun eq => off ((eq.trans fy) ▸ i))

theorem Screened.whole (h : Screened G J a g) (p : Projection J H U f) (stop : Exhausted H U)
    (sym : ∀ i j, J i j = J j i) (symH : ∀ i j, H i j = H j i) :
    Undivided G a f U g := by
  induction g with
  | tip => trivial
  | fork B l r il ir =>
    obtain ⟨hl,hr,sl,sr⟩ := h
    exact ⟨fun e => (hl e).whole p stop sym symH,fun e => (hr e).whole p stop sym symH,
      il sl,ir sr⟩

theorem Piece.screened_layout (piece : Piece (improve G k) H U) (stop : Exhausted H U)
    (sym : ∀ i j, G i j = G j i) (low : a ≤ k) (link : g.Linked) (all : g.names = univ)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Screened G (improve G k) a g) :
    ∃ L, Layout (induced H U) (3*a) L U ∧ ∀ C ∈ L, C.card ≤ m := by
  obtain ⟨symH,f,p⟩ := piece.project (improve_sym sym)
  have seen : U ⊆ g.names.image f := by
    rw [all]
    exact fun x mx => mem_image.mpr ⟨x,mem_univ _,p.fixed x mx⟩
  exact (h.whole p stop (improve_sym sym) symH).layout link seen sizes sym symH low p.model

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
