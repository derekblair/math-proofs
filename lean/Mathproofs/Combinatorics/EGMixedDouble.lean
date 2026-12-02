import Mathproofs.Combinatorics.EGCrossPath
import Mathproofs.Combinatorics.EGSameColorCap

namespace EGThreeDefects
open SimpleGraph

universe u
variable {V : Type u} [DecidableEq V]

/-- Two copies identified at r, with a single added edge between the two tagged copies of b. -/
def mixedDouble (G : SimpleGraph V) (r b : V) : SimpleGraph (DoubleVertex r) :=
  sameColorCap (doubledGraph G r) (doubleCopy r true b) (doubleCopy r false b)

/-- A new dyadic cycle in the actual mixed join implies two actual simple terminal paths
of opposite parity in the original graph, whose lengths sum to one less than that cycle. -/
theorem mixedDouble_dyadic_paths (G : SimpleGraph V) (r b : V)
    (hbr : b ≠ r) (hb : b ∈ G.support)
    (hG : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2 ^ k)
    {w : DoubleVertex r} (p : (mixedDouble G r b).Walk w w) (hp : p.IsCycle)
    {k : ℕ} (hk : 0 < k) (hlen : p.length = 2 ^ k) :
    ∃ q s : G.Walk b r, q.IsPath ∧ s.IsPath ∧
      q.length + s.length + 1 = 2 ^ k ∧ q.length % 2 ≠ s.length % 2 := by
  rcases cycle_or_old_path_of_cap p hp with ⟨q, hq, hqLen⟩ | ⟨q, hq, hqLen⟩
  · obtain ⟨p', hp', hpLen⟩ := doubledGraph_cycle_projects G r q hq
    exact (hG _ p' hp' k hk (hpLen.trans (hqLen.trans hlen))).elim
  · obtain ⟨a, b', ha, hb', hab⟩ := doubledGraph_cross_path_projects G r hbr hb q hq
    have hsum : a.length + b'.length + 1 = 2 ^ k :=
      (congrArg (· + 1) hab).trans (hqLen.trans hlen)
    have heven : (2 ^ k : ℕ) % 2 = 0 := by
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ]
        omega
    refine ⟨a, b', ha, hb', hsum, ?_⟩
    omega

#print axioms EGThreeDefects.mixedDouble_dyadic_paths

private theorem cap_nDegree_mono {W : Type u} [Finite W] (G : SimpleGraph W) (a b w : W) :
    ndegree G w ≤ ndegree (sameColorCap G a b) w := by
  apply Set.ncard_mono
  intro z hz
  change G.Adj w z at hz
  exact (SimpleGraph.fromEdgeSet_adj _).mpr
    ⟨Or.inl ((SimpleGraph.mem_edgeSet G).mpr hz), hz.ne⟩

private theorem cap_neighbor_left {W : Type u} (G : SimpleGraph W) {a b : W} (hab : a ≠ b) :
    (sameColorCap G a b).neighborSet a = insert b (G.neighborSet a) := by
  ext z
  rw [Set.mem_insert_iff]
  change (sameColorCap G a b).Adj a z ↔ z = b ∨ G.Adj a z
  rw [sameColorCap, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hne⟩
    rcases h with hG | hnew
    · exact Or.inr ((SimpleGraph.mem_edgeSet G).mp hG)
    · have hs := Set.mem_singleton_iff.mp hnew
      have hz : z = b := by
        rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hab h).elim
      exact Or.inl hz
  · rintro (rfl | hG)
    · exact ⟨Or.inr (Set.mem_singleton _), hab⟩
    · exact ⟨Or.inl ((SimpleGraph.mem_edgeSet G).mpr hG), hG.ne⟩

private theorem cap_neighbor_right {W : Type u} (G : SimpleGraph W) {a b : W} (hab : a ≠ b) :
    (sameColorCap G a b).neighborSet b = insert a (G.neighborSet b) := by
  have hs : sameColorCap G a b = sameColorCap G b a := by
    unfold sameColorCap
    rw [Sym2.eq_swap]
  rw [hs, cap_neighbor_left G hab.symm]

/-- Both defects have degree at least three after the mixed construction. -/
theorem mixedDouble_min_degree [Fintype V] (G : SimpleGraph V) (r b : V)
    (hbr : b ≠ r) (hr : ndegree G r = 2) (hb : ndegree G b = 2)
    (hrest : ∀ v : V, v ≠ r → v ≠ b → 3 ≤ ndegree G v) :
    ∀ w : DoubleVertex r, 3 ≤ ndegree (mixedDouble G r b) w := by
  have hbSupport : b ∈ G.support := by
    by_contra h
    have hs : G.neighborSet b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (show G.Adj b x from hx).mem_support_left
    simp [ndegree, hs] at hb
  have hs (t : Bool) : doubleCopy r t b ∈ (G.map (doubleCopy r t)).support := by
    rw [SimpleGraph.support_map]
    exact ⟨b, hbSupport, rfl⟩
  have hnone (t : Bool) : doubleCopy r t b ≠ none := by
    intro h
    apply hbr
    calc
      b = doubleProject r (doubleCopy r t b) := (doubleProject_copy r t b).symm
      _ = doubleProject r none := congrArg (doubleProject r) h
      _ = r := rfl
  have h0 := hs false
  have h1 := hs true
  have hab : doubleCopy r true b ≠ doubleCopy r false b := by
    intro h
    exact hnone true (double_support_inter G r (h.symm ▸ h0) h1)
  have hn : ¬ (doubledGraph G r).Adj (doubleCopy r true b) (doubleCopy r false b) := by
    intro h
    change (G.map (doubleCopy r false)).Adj _ _ ∨
      (G.map (doubleCopy r true)).Adj _ _ at h
    rcases h with h | h
    · exact hnone true (double_support_inter G r h.mem_support_left h1)
    · exact hnone false (double_support_inter G r h0 h.mem_support_right)
  have hb1 : ndegree (mixedDouble G r b) (doubleCopy r true b) = 3 := by
    change ((sameColorCap (doubledGraph G r) _ _).neighborSet _).ncard = 3
    have hns : doubleCopy r false b ∉
        (doubledGraph G r).neighborSet (doubleCopy r true b) := hn
    rw [cap_neighbor_left (doubledGraph G r) hab, Set.ncard_insert_of_notMem hns]
    change ndegree (doubledGraph G r) _ + 1 = 3
    rw [doubledGraph_other_degree G r true hbr, hb]
  have hb0 : ndegree (mixedDouble G r b) (doubleCopy r false b) = 3 := by
    change ((sameColorCap (doubledGraph G r) _ _).neighborSet _).ncard = 3
    have hns : doubleCopy r true b ∉
        (doubledGraph G r).neighborSet (doubleCopy r false b) := fun h =>
      hn (show (doubledGraph G r).Adj (doubleCopy r false b) (doubleCopy r true b) from h).symm
    rw [cap_neighbor_right (doubledGraph G r) hab, Set.ncard_insert_of_notMem hns]
    change ndegree (doubledGraph G r) _ + 1 = 3
    rw [doubledGraph_other_degree G r false hbr, hb]
  intro w
  have hm := cap_nDegree_mono (doubledGraph G r) (doubleCopy r true b) (doubleCopy r false b) w
  rcases doubleVertex_eq_root_or_copy r w with hw | ⟨tag, v, hvr, hw⟩
  · have hdr := doubledGraph_root_degree G r
    rw [hw, hdr, hr] at hm
    rw [hw]
    exact le_trans (by decide : 3 ≤ 2 * 2) hm
  · subst w
    by_cases he : v = b
    · subst v
      cases tag
      · rw [hb0]
      · rw [hb1]
    · rw [doubledGraph_other_degree G r tag hvr] at hm
      exact le_trans (hrest v hvr he) hm

#print axioms EGThreeDefects.mixedDouble_min_degree

/-- Any common parity of the terminal paths, not necessarily graph bipartiteness,
suffices for an actual degree-two/degree-two repair preserving dyadic-freeness. -/
theorem mixedDouble_two_defect_repair [Fintype V] (G : SimpleGraph V) (r b : V)
    (hbr : b ≠ r) (hr : ndegree G r = 2) (hb : ndegree G b = 2)
    (hrest : ∀ v : V, v ≠ r → v ≠ b → 3 ≤ ndegree G v)
    (hG : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2 ^ k)
    (hpar : ∀ q s : G.Walk b r, q.IsPath → s.IsPath → q.length % 2 = s.length % 2) :
    (∀ w : DoubleVertex r, 3 ≤ ndegree (mixedDouble G r b) w) ∧
    (∀ w : DoubleVertex r, ∀ p : (mixedDouble G r b).Walk w w, p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2 ^ k) := by
  constructor
  · exact mixedDouble_min_degree G r b hbr hr hb hrest
  · intro w p hp k hk hlen
    have hbs : b ∈ G.support := by
      by_contra h
      have hs : G.neighborSet b = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h (show G.Adj b x from hx).mem_support_left
      simp [ndegree, hs] at hb
    obtain ⟨q, s, hq, hs, _, hneq⟩ := mixedDouble_dyadic_paths G r b hbr hbs hG p hp hk hlen
    exact hneq (hpar q s hq hs)

#print axioms EGThreeDefects.mixedDouble_two_defect_repair

/-- In a minimum-order search, a smaller mixed double must create a dyadic cycle;
therefore this original two-terminal block exhibits the opposite-parity path pair. -/
theorem shorter_mixedDouble_forces_path_pair [Fintype V] (G : SimpleGraph V) (r b : V)
    (hbr : b ≠ r) (hr : ndegree G r = 2) (hb : ndegree G b = 2)
    (hrest : ∀ v : V, v ≠ r → v ≠ b → 3 ≤ ndegree G v)
    (hG : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2 ^ k)
    (n : ℕ) (hsize : 2 * Fintype.card V - 1 < n)
    (hmin : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      0 < Fintype.card W → Fintype.card W < n → (∀ x : W, 3 ≤ ndegree H x) →
      ∃ (x : W) (p : H.Walk x x) (k : ℕ), p.IsCycle ∧ 0 < k ∧ p.length = 2 ^ k) :
    ∃ (q s : G.Walk b r) (k : ℕ), q.IsPath ∧ s.IsPath ∧ 0 < k ∧
      q.length + s.length + 1 = 2 ^ k ∧ q.length % 2 ≠ s.length % 2 := by
  have ht : Fintype.card (DoubleVertex r) < n := (card_doubleVertex r).symm ▸ hsize
  have hpos : 0 < Fintype.card (DoubleVertex r) := Fintype.card_pos_iff.mpr ⟨none⟩
  obtain ⟨w, p, k, hp, hk, hlen⟩ := hmin (DoubleVertex r) (mixedDouble G r b) hpos ht
    (mixedDouble_min_degree G r b hbr hr hb hrest)
  have hbs : b ∈ G.support := by
    by_contra h
    have hs : G.neighborSet b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (show G.Adj b x from hx).mem_support_left
    simp [ndegree, hs] at hb
  obtain ⟨q, s, hq, hs, hsum, hpar⟩ := mixedDouble_dyadic_paths G r b hbr hbs hG p hp hk hlen
  exact ⟨q, s, k, hq, hs, hk, hsum, hpar⟩

#print axioms EGThreeDefects.shorter_mixedDouble_forces_path_pair

end EGThreeDefects
