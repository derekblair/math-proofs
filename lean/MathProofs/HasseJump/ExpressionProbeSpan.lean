import MathProofs.HasseJump.ExpressionProbeRankPool

/-! # Exchange and restriction in a family of independent tags

Take a smallest intermediate set that still spans the requested vector.
If an unwanted tag remains, exchange it for that vector. The deletion
hypothesis would then put the tag in the span of the other tags.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

def Spanned (B : Finset (V × Bool)) (p : V × Bool) :=
  pairVector G p ∈ Submodule.span (ZMod 2) (pairVector G '' (↑B : Set (V × Bool)))

def FreeFamily (B : Finset (V × Bool)) :=
  LinearIndependent (ZMod 2) (fun p : ↥B => pairVector G p.val)

variable {G} {A B : Finset (V × Bool)} {p : V × Bool}

theorem spanned_mem (h : p ∈ B) : Spanned G B p :=
  Submodule.subset_span ⟨p,h,rfl⟩

private theorem pool_span_le (sub : ∀ q ∈ A, Spanned G B q) :
    Submodule.span (ZMod 2) (pairVector G '' (↑A : Set (V × Bool))) ≤
    Submodule.span (ZMod 2) (pairVector G '' (↑B : Set (V × Bool))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  exact sub q hq

theorem Spanned.trans (h : Spanned G A p) (sub : ∀ q ∈ A, Spanned G B q) :
    Spanned G B p :=
  pool_span_le sub h

theorem FreeFamily.sub (h : FreeFamily G B) (sub : A ⊆ B) : FreeFamily G A := by
  have li : LinearIndepOn (ZMod 2) (pairVector G) ↑B := h
  exact li.mono (coe_subset.mpr sub)

theorem FreeFamily.insert (h : FreeFamily G B) (out : ¬ Spanned G B p) :
    FreeFamily G (insert p B) := by
  have li : LinearIndepOn (ZMod 2) (pairVector G) ↑B := h
  change LinearIndepOn (ZMod 2) (pairVector G) (↑(Insert.insert p B) : Set (V × Bool))
  rw [coe_insert]
  exact li.insert out

theorem FreeFamily.restrict (h : FreeFamily G B) (s : Spanned G B p) (sub : A ⊆ B)
    (drop : ∀ q ∈ B, q ∉ A → Spanned G (B.erase q) p) : Spanned G A p := by
  classical
  let good := B.powerset.filter fun C => A ⊆ C ∧ Spanned G C p
  have start : B ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl B),sub,s⟩
  obtain ⟨C,hc,least⟩ := exists_min_image good Finset.card ⟨B,start⟩
  obtain ⟨small,ac,sp⟩ := mem_filter.mp hc
  have cb := mem_powerset.mp small
  have ca : C ⊆ A := by
    intro q hq
    by_contra miss
    have needed : ¬ Spanned G (C.erase q) p := by
      intro shorter
      have keep : A ⊆ C.erase q := fun _ m =>
        mem_erase.mpr ⟨fun e => miss (e ▸ m),ac m⟩
      have le := least (C.erase q) (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans cb),keep,shorter⟩)
      have := card_erase_add_one hq
      omega
    have exchange : Spanned G (Insert.insert p (C.erase q)) q := by
      have expanded : Spanned G (Insert.insert q (C.erase q)) p := by rwa [insert_erase hq]
      unfold Spanned at expanded needed ⊢
      rw [coe_insert,Set.image_insert_eq] at expanded ⊢
      exact mem_span_insert_exchange expanded needed
    have bad : Spanned G (B.erase q) q := by
      apply exchange.trans
      intro z hz
      rcases mem_insert.mp hz with rfl | he
      · exact drop q (cb hq) miss
      · exact spanned_mem (erase_subset_erase q cb he)
    have li : LinearIndepOn (ZMod 2) (pairVector G) ↑B := h
    rw [Spanned,coe_erase] at bad
    exact li.notMem_span (cb hq) bad
  rw [← Subset.antisymm ca ac]
  exact sp

theorem pool_le (sub : ∀ q ∈ A, Spanned G B q) : poolRank G A ≤ B.card := by
  letI := Module.Finite.span_of_finite (ZMod 2) (B.finite_toSet.image (pairVector G))
  refine (Submodule.finrank_mono (pool_span_le sub)).trans ?_
  rw [Set.image_eq_range]
  exact (finrank_range_le_card (R := ZMod 2) (fun p : ↥B => pairVector G p.val)).trans_eq
    (Fintype.card_coe B)

end HasseJump.Clique.Search.Probe
