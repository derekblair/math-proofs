module

public import K4D9R.Dense7
public import K4D9R.K5mK3

/-!
K4D9R.PureMath — B3 item 1 (DESIGN_REST_NEON §5.3; native, Neon review pending). Set-level dense facts and the two
structural closures: for disjoint vertex sets A, B with many C-edges (`eIn C S` = edges of C[S]),
* `no_k5m_k3`: A ⊇ K5 − e (|A| = 5, 6, 7 with e ≥ 9, 13, 17) and B ⊇ K3 (|B| = 3, 5, 6, 7 with e ≥ 3, 7, 10, 15) is
  impossible under SC + C8-free (K4D9R.k5m_k3);
* `no_two_k4`: A, B ⊇ K4 (each via K5 − e as above) is impossible (K4D9R.two_k4).
-/

@[expose] public section
namespace K4D9R
open SimpleGraph Finset K4D10M K4D9R.Dense
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- number of C-edges inside S -/
noncomputable def eIn (C : SimpleGraph V) (S : Finset V) : ℕ := (C.induce (S : Set V)).edgeFinset.card

theorem enc (C : SimpleGraph V) (S : Finset V) {n : ℕ} (hS : S.card = n) :
    ∃ u : Fin n → V, Function.Injective u ∧ (∀ i, u i ∈ S) ∧
      cntL n (fun i j => decide (C.Adj (u i) (u j))) = 2 * eIn C S := by
  have hc : Fintype.card (S : Set V) = n := by simp [hS]
  let e : (S : Set V) ≃ Fin n := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), fun i => (e.symm i).2, ?_⟩
  have h1 := cnt2_eq ((C.induce (S : Set V)).comap e.symm)
  have h2 := (Iso.comap e.symm (C.induce (S : Set V))).card_edgeFinset_eq
  unfold eIn
  rw [← h2, ← h1]
  rfl

theorem rel_symm (C : SimpleGraph V) {n : ℕ} (u : Fin n → V) :
    ∀ i j, decide (C.Adj (u i) (u j)) = decide (C.Adj (u j) (u i)) := fun i j => by rw [C.adj_comm]

theorem rel_irr (C : SimpleGraph V) {n : ℕ} (u : Fin n → V) : ∀ i, decide (C.Adj (u i) (u i)) = false :=
  fun i => by simp

/-- the dense sets that contain K5 − e -/
def K5mHyp (C : SimpleGraph V) (S : Finset V) : Prop :=
  (S.card = 5 ∧ 9 ≤ eIn C S) ∨ (S.card = 6 ∧ 13 ≤ eIn C S) ∨ (S.card = 7 ∧ 17 ≤ eIn C S)

/-- the dense sets that contain K3 -/
def K3Hyp (C : SimpleGraph V) (S : Finset V) : Prop :=
  (S.card = 3 ∧ 3 ≤ eIn C S) ∨ (S.card = 5 ∧ 7 ≤ eIn C S) ∨ (S.card = 6 ∧ 10 ≤ eIn C S) ∨ (S.card = 7 ∧ 15 ≤ eIn C S)

theorem k5m_of (C : SimpleGraph V) (S : Finset V) (h : K5mHyp C S) :
    ∃ a0 a1 a2 a3 a4, a0 ∈ S ∧ a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S ∧ C.Adj a0 a1 ∧ C.Adj a0 a2 ∧ C.Adj a0 a3 ∧
      C.Adj a0 a4 ∧ C.Adj a1 a2 ∧ C.Adj a1 a3 ∧ C.Adj a1 a4 ∧ C.Adj a2 a3 ∧ C.Adj a2 a4 ∧ a3 ≠ a4 := by
  rcases h with ⟨hS, he⟩ | ⟨hS, he⟩ | ⟨hS, he⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨a0, a1, a2, a3, a4, c01, c02, c03, c04, c12, c13, c14, c23, c24, h34⟩ :=
      k5m5 _ (rel_symm C u) (rel_irr C u) (by omega)
    simp only [decide_eq_true_eq] at *
    exact ⟨_, _, _, _, _, hm a0, hm a1, hm a2, hm a3, hm a4, c01, c02, c03, c04, c12, c13, c14, c23, c24,
      fun e => h34 (hu e)⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨a0, a1, a2, a3, a4, c01, c02, c03, c04, c12, c13, c14, c23, c24, h34⟩ :=
      k5m6 _ (rel_symm C u) (rel_irr C u) (by omega)
    simp only [decide_eq_true_eq] at *
    exact ⟨_, _, _, _, _, hm a0, hm a1, hm a2, hm a3, hm a4, c01, c02, c03, c04, c12, c13, c14, c23, c24,
      fun e => h34 (hu e)⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨a0, a1, a2, a3, a4, c01, c02, c03, c04, c12, c13, c14, c23, c24, h34⟩ :=
      k5m7 _ (rel_symm C u) (rel_irr C u) (by omega) (by omega)
    simp only [decide_eq_true_eq] at *
    exact ⟨_, _, _, _, _, hm a0, hm a1, hm a2, hm a3, hm a4, c01, c02, c03, c04, c12, c13, c14, c23, c24,
      fun e => h34 (hu e)⟩

theorem tri3 (C : SimpleGraph V) (S : Finset V) (hS : S.card = 3) (he : 3 ≤ eIn C S) :
    ∃ i j k, decide (C.Adj i j) = true ∧ decide (C.Adj i k) = true ∧ decide (C.Adj j k) = true ∧
      i ∈ S ∧ j ∈ S ∧ k ∈ S := by
  obtain ⟨u, hu, hm, hc⟩ := enc C S hS
  have hall : ∀ i j : Fin 3, i ≠ j → decide (C.Adj (u i) (u j)) = true := by
    by_contra hne
    push Not at hne
    obtain ⟨i, j, hij, hf⟩ := hne
    have hfj : decide (C.Adj (u j) (u i)) = false := by rw [rel_symm]; simpa using hf
    simp only [cntL, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hc
    fin_cases i <;> fin_cases j <;> simp_all <;>
      (split_ifs at hc <;> simp at hc <;> omega)
  exact ⟨u 0, u 1, u 2, hall 0 1 (by decide), hall 0 2 (by decide), hall 1 2 (by decide), hm 0, hm 1, hm 2⟩

theorem tri_of (C : SimpleGraph V) (S : Finset V) (h : K3Hyp C S) :
    ∃ b0 b1 b2, b0 ∈ S ∧ b1 ∈ S ∧ b2 ∈ S ∧ C.Adj b0 b1 ∧ C.Adj b0 b2 ∧ C.Adj b1 b2 := by
  rcases h with ⟨hS, he⟩ | ⟨hS, he⟩ | ⟨hS, he⟩ | ⟨hS, he⟩
  · obtain ⟨i, j, k, a, b, c, hi, hj, hk⟩ := tri3 C S hS he
    simp only [decide_eq_true_eq] at a b c
    exact ⟨i, j, k, hi, hj, hk, a, b, c⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨i, j, k, a, b, c⟩ := tri5 _ (rel_symm C u) (rel_irr C u) (by omega)
    simp only [decide_eq_true_eq] at a b c
    exact ⟨_, _, _, hm i, hm j, hm k, a, b, c⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨i, j, k, a, b, c⟩ := tri6 _ (rel_symm C u) (rel_irr C u) (by omega)
    simp only [decide_eq_true_eq] at a b c
    exact ⟨_, _, _, hm i, hm j, hm k, a, b, c⟩
  · obtain ⟨u, hu, hm, hc⟩ := enc C S hS
    obtain ⟨i, j, k, a, b, c⟩ := tri7 _ (rel_symm C u) (rel_irr C u) (by omega)
    simp only [decide_eq_true_eq] at a b c
    exact ⟨_, _, _, hm i, hm j, hm k, a, b, c⟩

local macro "dne" hne:term : tactic =>
  `(tactic| first | exact SimpleGraph.ne_of_adj _ ‹_› | assumption | (apply $hne <;> assumption))

theorem no_k5m_k3 {G C : SimpleGraph V} (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (A B : Finset V)
    (hd : Disjoint A B) (hA : K5mHyp C A) (hB : K3Hyp C B) : False := by
  obtain ⟨a0, a1, a2, a3, a4, m0, m1, m2, m3, m4, c01, c02, c03, c04, c12, c13, c14, c23, c24, h34⟩ := k5m_of C A hA
  obtain ⟨b0, b1, b2, n0, n1, n2, d01, d02, d12⟩ := tri_of C B hB
  refine k5m_k3 hsc hfree a0 a1 a2 a3 a4 b0 b1 b2 ?_ c01 c02 c03 c04 c12 c13 c14 c23 c24 d01 d02 d12
  have hne : ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y := fun hx hy h => Finset.disjoint_left.1 hd hx (h ▸ hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩ <;> dne hne

theorem no_two_k4 {G C : SimpleGraph V} (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (A B : Finset V)
    (hd : Disjoint A B) (hA : K5mHyp C A) (hB : K5mHyp C B) : False := by
  obtain ⟨a0, a1, a2, a3, -, m0, m1, m2, m3, -, c01, c02, c03, -, c12, c13, -, c23, -, -⟩ := k5m_of C A hA
  obtain ⟨b0, b1, b2, b3, -, n0, n1, n2, n3, -, d01, d02, d03, -, d12, d13, -, d23, -, -⟩ := k5m_of C B hB
  refine two_k4 hsc hfree a0 a1 a2 a3 b0 b1 b2 b3 ?_ ?_ ?_
  · have hne : ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y := fun hx hy h => Finset.disjoint_left.1 hd hx (h ▸ hy)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩, ?_⟩ <;> dne hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy <;>
      first | exact absurd rfl hxy | assumption | exact C.adj_symm ‹_›
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy <;>
      first | exact absurd rfl hxy | assumption | exact C.adj_symm ‹_›

end K4D9R
end
