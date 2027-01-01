import MathProofs.HasseJump.ExpressionProbeThinning

/-! # Every minimum terminal separation has an independent lower witness

The minimal pool argument is an existence proof. It does not charge
the work of testing a deletion against all the competing sides.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {W U T S : Finset V} {r : ℕ} {E : Finset (V × Bool)}

theorem Enough.thin (h : Enough G W U r E) :
    ∃ F ⊆ E, Enough G W U r F ∧
      ∀ p ∈ F, ∀ q ∈ F, p.1 ∉ W → p.1 = q.1 → p = q := by
  classical
  let good := E.powerset.filter (Enough G W U r)
  have exist : E ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl E),h⟩
  obtain ⟨F,m,least⟩ := exists_min_image good Finset.card ⟨E,exist⟩
  obtain ⟨sub,keep⟩ := mem_filter.mp m
  have inside := mem_powerset.mp sub
  have essential (x) (hx : x ∈ F) : ¬ Enough G W U r (F.erase x) := by
    intro ok
    have le := least (F.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans inside),ok⟩)
    have := card_erase_add_one hx
    omega
  refine ⟨F,inside,keep,?_⟩
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy free eq
  change x = y at eq
  subst y
  change x ∉ W at free
  have either := keep.erase_pair free
  cases a <;> cases b
  · rfl
  · exact (either.elim (essential _ hx) (essential _ hy)).elim
  · exact (either.elim (essential _ hy) (essential _ hx)).elim
  · rfl

theorem certificate_of_minimum (side : T ∩ S = W)
    (best : ∀ A, T ∩ A = W → cutRank G S ≤ cutRank G A) :
    RankCertificate G T W S := by
  let U := univ \ (T \ W)
  have wt : W ⊆ T := by rw [← side]; exact inter_subset_left
  have wu : W ⊆ U := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_sdiff.mp m).2 hx⟩
  have h : Enough G W U (cutRank G S) (owners U) := by
    intro A wa au
    have eq : T ∩ A = W := by
      refine Subset.antisymm ?_ (subset_inter wt wa)
      intro x hx
      obtain ⟨xt,xa⟩ := mem_inter.mp hx
      by_contra no
      exact (mem_sdiff.mp (au xa)).2 (mem_sdiff.mpr ⟨xt,no⟩)
    have sub : owners A ⊆ owners U := fun _ m =>
      mem_product.mpr ⟨au (mem_product.mp m).1,mem_univ _⟩
    rw [inter_eq_right.mpr sub,pool_full]
    exact Nat.add_le_add_left (best A eq) _
  obtain ⟨F,sub,keep,unique⟩ := h.thin
  have big := keep U wu (Subset.refl U)
  rw [inter_eq_left.mpr sub] at big
  obtain ⟨B,inc,ind,card⟩ := pool_basis G F
  exact ⟨side,B,fun _ m => (mem_product.mp (sub (inc m))).1,
    fun p hp q hq => unique p (inc hp) q (inc hq),ind,big.trans_eq card.symm⟩

theorem certificate_iff :
    RankCertificate G T W S ↔ T ∩ S = W ∧
      ∀ A, T ∩ A = W → cutRank G S ≤ cutRank G A :=
  ⟨fun h => ⟨h.1,h.minimum⟩,fun h => certificate_of_minimum h.1 h.2⟩

end HasseJump.Clique.Search.Probe
