import MathProofs.HasseJump.BagLeafForcedPair

/-! # What a failed forcing test returns

I contains the near side and its boundary, O the near side. A source
shore might also pay for a useless output port, so we do not impose
O ⊆ I. Only the difference I minus O is charged.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {x y : Fin n} {I O : Area n}

structure Gap (G : Fin n → Fin n → Bool) (k : ℕ) (x y : Fin n) (I O : Area n) : Prop where
  out : x ∉ I
  inside : y ∈ O
  closed : ∀ a ∈ O, ∀ b, G a b = true → b ∈ I
  size : (I \ O).card ≤ k

theorem Gap.flip (sym : ∀ a b, G a b = G b a) (h : Gap G k x y I O) :
    Gap G k y x (univ \ O) (univ \ I) := by
  refine ⟨fun m => (mem_sdiff.mp m).2 h.inside,mem_sdiff.mpr ⟨mem_univ _,h.out⟩,?_,?_⟩
  · intro a ma b e
    exact mem_sdiff.mpr ⟨mem_univ _,fun mb =>
      (mem_sdiff.mp ma).2 (h.closed b mb a ((sym b a).trans e))⟩
  have eq : (univ \ O) \ (univ \ I) = I \ O := by ext a; simp [and_comm]
  rw [eq]
  exact h.size

theorem Gap.blocks (h : Gap G k x y I O) (ne : x ≠ y) : forcedPair G k x y = false := by
  have shore : Shore G univ {x,y} k ∅ {y} (I ∪ {y}) (O.erase x) := by
    have sub : (I ∪ {y}) \ O.erase x ⊆ I \ O := by
      intro a m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      rcases mem_union.mp i with ma | ma
      · exact mem_sdiff.mpr ⟨ma,fun hit => j
          (mem_erase.mpr ⟨fun e => h.out (e ▸ ma),hit⟩)⟩
      rw [mem_singleton.mp ma] at j
      exact (j (mem_erase.mpr ⟨ne.symm,h.inside⟩)).elim
    refine ⟨by simp,by simp,singleton_subset_iff.mpr (mem_union_right _ (mem_singleton_self _)),?_,
      fun a ma b _ e => mem_union_left _ (h.closed a (mem_erase.mp ma).2 b e),?_,?_⟩
    · refine disjoint_left.mpr fun v m hv => ?_
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact j (mem_union_right _ ((mem_insert.mp i).resolve_left (mem_erase.mp hv).1))
    · refine disjoint_left.mpr fun v m hv => ?_
      rcases mem_insert.mp m with rfl | q
      · exact h.out (mem_sdiff.mp (sub hv)).1
      rw [mem_singleton.mp q] at hv
      exact (mem_sdiff.mp (sub hv)).2 h.inside
    simpa only [card_empty,Nat.sub_zero] using (card_le_card sub).trans h.size
  obtain ⟨T,a,b,c⟩ := shore.network_cut
  have res := (Flow.run_spec Guide.source Guide.sink (k+1) (Guide.network G univ {x,y} k ∅ {y})).1
  unfold forcedPair trial
  cases e : (Flow.run Guide.source Guide.sink (k+1) (Guide.network G univ {x,y} k ∅ {y})).1 with
  | some => rfl
  | none =>
    rw [e] at res
    obtain ⟨_,low⟩ := res
    have bad := low T a b
    rw [c] at bad
    have cap := shore.2.2.2.2.2.2
    simp only [card_empty,Nat.sub_zero] at cap
    omega

theorem gap_of_false (ne : x ≠ y) (miss : forcedPair G k x y = false) :
    ∃ I O, Gap G k x y I O := by
  let es := Guide.network G univ {x,y} k ∅ {y}
  obtain ⟨res,count,_⟩ := Flow.run_spec Guide.source Guide.sink (k+1) es
  change (Flow.run Guide.source Guide.sink (k+1) es).1.isNone = false at miss
  cases e : (Flow.run Guide.source Guide.sink (k+1) es).1 with
  | none => simp [e] at miss
  | some T =>
    rw [e] at res
    obtain ⟨a,b,eq,_⟩ := res
    have low : Flow.cap T es ≤ k := by omega
    have high : Flow.cap T (highArcs G univ {x,y} ∅ {y}) = 0 := by
      unfold es at low
      rw [Guide.network,Flow.cap_append,cap_repeatArcs] at low
      by_contra bad
      have h := Nat.mul_le_mul_left (k+1) (Nat.one_le_iff_ne_zero.mpr bad)
      rw [mul_one] at h
      omega
    obtain ⟨start,finish,splitPort,move⟩ := highArcs_zero.mp high
    have free (v : Fin n) : v ∈ (univ : Area n) \ ∅ := by simp
    refine ⟨inputs univ ∅ T,outputs univ ∅ T,?_,?_,?_,?_⟩
    · intro m
      exact b (finish x (by simp [ne]) (splitPort x (by simp) (mem_filter.mp m).2))
    · exact mem_filter.mpr ⟨free _,splitPort y (by simp) (start y (mem_singleton_self _) a)⟩
    · intro u hu v edge
      exact mem_filter.mpr ⟨free _,move u v (free _) (free _) edge (mem_filter.mp hu).2⟩
    exact (network_exact high k).symm.le.trans low

end HasseJump.Frontier.Detour.Leaf.Improve
