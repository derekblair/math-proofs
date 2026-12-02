module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
K4D10M.LadA — counting and connectivity lemmas on Finsets for the ladder induction (native, Neon review pending).
`pc G S` = number of ordered adjacent pairs inside `S` (= 2·e(G[S])); `dS G v S` = neighbours of `v` in `S`;
`RT G T` = reachability using vertices of `T` only.
-/

@[expose] public section
namespace K4D10M.Lad
open SimpleGraph Finset

set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

def pc (S : Finset W) : ℕ := ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card
def dS (v : W) (S : Finset W) : ℕ := (S.filter (G.Adj v)).card
def RT (T : Finset W) : W → W → Prop := Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ G.Adj a b)

theorem pc_le (S : Finset W) : pc G S ≤ S.card * S.card - S.card := by
  rw [← Finset.offDiag_card]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  simp only [Finset.mem_offDiag]
  exact ⟨hp.1.1, hp.1.2, G.ne_of_adj hp.2⟩

theorem pc_erase (S : Finset W) (v : W) : pc G S ≤ pc G (S.erase v) + 2 * dS G v S := by
  unfold pc dS
  set N := S.filter (G.Adj v)
  have hsub : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ⊆
      ((S.erase v ×ˢ S.erase v).filter (fun p => G.Adj p.1 p.2) ∪ ({v} ×ˢ N)) ∪ (N ×ˢ {v}) := by
    rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_singleton, N]
    by_cases hav : a = v
    · subst hav; left; right; exact ⟨rfl, hb, hab⟩
    · by_cases hbv : b = v
      · subst hbv; right; exact ⟨⟨ha, hab.symm⟩, rfl⟩
      · left; left; exact ⟨⟨⟨hav, ha⟩, hbv, hb⟩, hab⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by rw [Finset.card_product, Finset.card_product]; simp; omega

theorem pc_split (S A B : Finset W) (hA : A ⊆ S) (hB : B ⊆ S)
    (h : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) :
    pc G S ≤ pc G A + pc G B := by
  unfold pc
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  rintro ⟨a, b⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
  rcases h a hp.1.1 b hp.1.2 hp.2 with h1 | h1
  · left; exact ⟨h1, hp.2⟩
  · right; exact ⟨h1, hp.2⟩

theorem pc_mono {S T : Finset W} (h : S ⊆ T) : pc G S ≤ pc G T := by
  unfold pc
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩

theorem pc_eq_sum (S : Finset W) : pc G S = ∑ u ∈ S, dS G u S := by
  unfold pc dS
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.card_filter]

/-- some vertex of S has at most the average degree -/
theorem exists_low (S : Finset W) (hS : S.Nonempty) : ∃ v ∈ S, S.card * dS G v S ≤ pc G S := by
  by_contra hc
  push Not at hc
  have : ∑ u ∈ S, pc G S < ∑ u ∈ S, S.card * dS G u S := Finset.sum_lt_sum_of_nonempty hS hc
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← pc_eq_sum] at this
  exact lt_irrefl _ this

theorem RT_mem {T : Finset W} {x y : W} (hx : x ∈ T) (h : RT G T x y) : y ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ hs _ => exact hs.2.1

theorem RT_step {T : Finset W} {x a b : W} (h : RT G T x a) (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b) :
    RT G T x b := Relation.ReflTransGen.tail h ⟨ha, hb, hab⟩

def Conn (T : Finset W) : Prop := ∀ x ∈ T, ∀ y ∈ T, RT G T x y

/-- connectivity on a Finset lifts to `Preconnected` of any graph mapped injectively onto it -/
theorem pre_of_conn {X : Type*} (H : SimpleGraph X) (f : X → W) (hf : Function.Injective f)
    (hadj : ∀ a b, G.Adj (f a) (f b) → H.Adj a b) (T : Finset W) (hT : ∀ w ∈ T, ∃ a, f a = w)
    (hfT : ∀ a, f a ∈ T) (hc : Conn G T) : H.Preconnected := by
  intro a b
  have key : ∀ y, RT G T (f a) y → ∀ c, f c = y → H.Reachable a c := by
    intro y hy
    induction hy with
    | refl => intro c hc; rw [hf hc]
    | @tail y z _ hs ih =>
      intro c hc
      obtain ⟨d, hd⟩ := hT y hs.1
      refine (ih d hd).trans (Adj.reachable (hadj d c ?_))
      rw [hd, hc]; exact hs.2.2
  exact key _ (hc _ (hfT a) _ (hfT b)) b rfl

/-- a non-connected Finset splits into a reach-closed part and the rest, with no edges between -/
theorem split_of_not_conn (T : Finset W) (h : ¬ Conn G T) :
    ∃ A B : Finset W, A ⊆ T ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧ A.card + B.card = T.card ∧
      (∀ a ∈ T, ∀ b ∈ T, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) ∧ Disjoint A B ∧
      (∀ z ∈ T, z ∈ A ∨ z ∈ B) := by
  classical
  unfold Conn at h
  push Not at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨T.filter (RT G T x), T.filter (fun z => ¬ RT G T x z), Finset.filter_subset _ _,
    Finset.filter_subset _ _, ⟨x, by simp [hx]; exact Relation.ReflTransGen.refl⟩, ⟨y, by simp [hy, hxy]⟩,
    Finset.card_filter_add_card_filter_not _, ?_, Finset.disjoint_filter_filter_not _ _ _, ?_⟩
  swap
  · intro z hz; by_cases h : RT G T x z
    · left; simp [hz, h]
    · right; simp [hz, h]
  intro a ha b hb hab
  by_cases hra : RT G T x a
  · left; exact ⟨by simp [ha, hra], by simp [hb]; exact RT_step G hra ha hb hab⟩
  · right
    refine ⟨by simp [ha, hra], by simp [hb]; intro hrb; exact hra (RT_step G hrb hb ha hab.symm)⟩

end K4D10M.Lad
end
