import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Minimal

/-! The clique convention excludes singletons. All lone edges are tested in the host. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} (G : SimpleGraph V)

def Lone (x y : V) : Prop := G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

def TriangleFreeOn (S : Finset V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → G.Adj x y → G.Adj x z → ¬ G.Adj y z

def Free (S : Finset V) : Prop :=
  TriangleFreeOn G S ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ Lone G x y

def Independent (S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ G.Adj x y

/-- Maximality means that no vertex outside the clique can be added to it. -/
def Transversal (T : Finset V) : Prop :=
  ∀ C : Finset V, 2 ≤ C.card → G.IsClique (C : Set V) →
    (∀ z, (∀ x ∈ C, G.Adj z x) → z ∈ C) → ∃ x ∈ C, x ∈ T

def neighborsIn (S : Finset V) (v : V) := S.filter (G.Adj v)

theorem lone_symm {x y : V} (h : Lone G x y) : Lone G y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

theorem neighborhood_free (hk : G.CliqueFree 4) (S : Finset V) (v : V) :
    Free G (neighborsIn G S v) := by
  constructor
  · intro x y z hx hy hz hxy hxz hyz
    have tri : G.IsNClique 3 {x,y,z} :=
      G.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩
    apply hk _ (tri.insert (a := v) ?_)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
  · intro x y hx hy h
    exact h.2 ⟨v, (mem_filter.mp hx).2.symm, (mem_filter.mp hy).2.symm⟩

/-- For a set of anchors A and a residual R, check only the edges touching
anchors and the independence of the neighbors each anchor retains. -/
def Legal (A R : Finset V) : Prop :=
  Disjoint A R ∧ ∀ a ∈ A,
    (∀ x ∈ A ∪ R, ¬ Lone G a x) ∧ Independent G (neighborsIn G (A ∪ R) a)

theorem glue {A R S : Finset V} (h : Legal G A R) (hs : S ⊆ R) (hf : Free G S) :
    Free G (A ∪ S) ∧ (A ∪ S).card = A.card + S.card := by
  have sub : A ∪ S ⊆ A ∪ R := union_subset_union (Subset.refl _) hs
  have rule : ∀ {a x y}, a ∈ A → x ∈ A ∪ S → y ∈ A ∪ S →
      G.Adj a x → G.Adj a y → ¬ G.Adj x y := by
    intro a x y ha hx hy hax hay
    exact (h.2 a ha).2 (mem_filter.mpr ⟨sub hx,hax⟩) (mem_filter.mpr ⟨sub hy,hay⟩)
  refine ⟨⟨?_, ?_⟩, card_union_of_disjoint (Disjoint.mono_right hs h.1)⟩
  · intro x y z hx hy hz hxy hxz hyz
    rcases mem_union.mp hx with ha | hxs
    · exact rule ha hy hz hxy hxz hyz
    rcases mem_union.mp hy with ha | hys
    · exact rule ha hx hz hxy.symm hyz hxz
    rcases mem_union.mp hz with ha | hzs
    · exact rule ha hx hy hxz.symm hyz.symm hxy
    exact hf.1 hxs hys hzs hxy hxz hyz
  · intro x y hx hy hl
    rcases mem_union.mp hx with ha | hxs
    · exact (h.2 x ha).1 y (sub hy) hl
    rcases mem_union.mp hy with ha | hys
    · exact (h.2 y ha).1 x (sub hx) (lone_symm G hl)
    exact hf.2 hxs hys hl

variable [Fintype V]

/-- H(|V|) ≥ k, stated without an external numerical Ramsey assumption. -/
def Forces (V : Type*) [Fintype V] (k : ℕ) : Prop :=
  ∀ A : SimpleGraph V, TriangleFreeOn A univ →
    ∃ S : Finset V, k ≤ S.card ∧ Independent A S

def H13 (V : Type*) [Fintype V] : Prop := Forces V 13 ∧ ¬ Forces V 14

def HasFree (k : ℕ) : Prop := ∃ S : Finset V, k ≤ S.card ∧ Free G S

theorem transversal_of_free {S : Finset V} (hf : Free G S) :
    Transversal G (univ \ S) := by
  intro C hc clique maximal
  by_contra hn
  have sub : C ⊆ S := by
    intro x hx
    by_contra h
    exact hn ⟨x, hx, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hc
  have hxy := clique hx hy hne
  apply hf.2 (sub hx) (sub hy)
  refine ⟨hxy, ?_⟩
  rintro ⟨z, hxz, hyz⟩
  apply hf.1 (sub hx) (sub hy) _ hxy hxz hyz
  apply sub
  apply maximal z
  intro w hw
  by_cases h : x = w
  · exact h ▸ hxz.symm
  by_cases k : y = w
  · exact k ▸ hyz.symm
  exact False.elim (hf.1 (sub hx) (sub hy) (sub hw) hxy (clique hx hw h) (clique hy hw k))

theorem transversal_bound {k : ℕ} (h : HasFree G k) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - k ∧ Transversal G T := by
  obtain ⟨S,hS,hf⟩ := h
  refine ⟨univ \ S, ?_, transversal_of_free G hf⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  omega

end Erdos151
