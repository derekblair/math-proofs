module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bits

/-!
K4D9R.DenseDef — B3 item 1(b,c) definitions (DESIGN_REST_NEON §5.3; native, Neon review pending). A symmetric
irreflexive Bool relation `r` on `Fin n` is encoded by the bit mask `ofBits (Lr n r)` of its values on the pairs i < j
(pair {i, j}, i < j, at bit j(j−1)/2 + i); `rgN n m` decodes a mask. `Q2 n t1 t2 m`: if 2e ≥ t1 then K3, and if
2e ≥ t2 then K5 − e (shape of `K4D9R.k5m_k3`). The checks over all masks are in K4D9R.DenseC5 / DenseC6.*.
-/

@[expose] public section
namespace K4D9R.Dense
open SimpleGraph Finset

def rgN (n : ℕ) (m : ℕ) (i j : Fin n) : Bool :=
  if i.1 < j.1 then m.testBit (j.1 * (j.1 - 1) / 2 + i.1)
  else if j.1 < i.1 then m.testBit (i.1 * (i.1 - 1) / 2 + j.1) else false

def rgL (n : ℕ) (l : List Bool) (i j : Fin n) : Bool :=
  if i.1 < j.1 then l.getD (j.1 * (j.1 - 1) / 2 + i.1) false
  else if j.1 < i.1 then l.getD (i.1 * (i.1 - 1) / 2 + j.1) false else false

def pairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

def Lr (n : ℕ) (r : Fin n → Fin n → Bool) : List Bool :=
  (pairs n).map fun p => if h : p.1 < n ∧ p.2 < n then r ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else false

def ofBits (l : List Bool) : ℕ := l.foldr (fun b acc => Nat.bit b acc) 0

def cntL (n : ℕ) (r : Fin n → Fin n → Bool) : ℕ :=
  ((List.finRange n).map fun i => ((List.finRange n).map fun j => if r i j then 1 else 0).sum).sum

def triB (n : ℕ) (r : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).any fun j => (List.finRange n).any fun k => r i j && r i k && r j k

/-- K5 − e on a0..a4 with only a3a4 possibly missing -/
def k5mB (n : ℕ) (r : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun a0 => (List.finRange n).any fun a1 => r a0 a1 && (List.finRange n).any fun a2 =>
    r a0 a2 && r a1 a2 && (List.finRange n).any fun a3 => r a0 a3 && r a1 a3 && r a2 a3 &&
      (List.finRange n).any fun a4 => r a0 a4 && r a1 a4 && r a2 a4 && decide (a3 ≠ a4)

def Q2 (n t1 t2 : ℕ) (m : ℕ) : Bool :=
  (!(decide (t1 ≤ cntL n (rgN n m))) || triB n (rgN n m)) && (!(decide (t2 ≤ cntL n (rgN n m))) || k5mB n (rgN n m))

def allR (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f (lo + k) && allR lo k f

theorem allR_sound (lo : ℕ) : ∀ (k : ℕ) (f : ℕ → Bool), allR lo k f = true → ∀ m, lo ≤ m → m < lo + k → f m = true
  | 0, _, _, m, h1, h2 => absurd h2 (by omega)
  | k + 1, f, h, m, h1, h2 => by
    simp only [allR, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (lo + k) with h3 | h3
    · exact allR_sound lo k f h.2 m h1 h3
    · have : m = lo + k := by omega
      subst this; exact h.1

/-- chunk cover: K chunks of length L starting at i * L -/
theorem cover (f : ℕ → Bool) (K L : ℕ) (h : ∀ i < K, allR (i * L) L f = true) : ∀ m < K * L, f m = true := by
  intro m hm
  have hL : 0 < L := by rcases Nat.eq_zero_or_pos L with h0 | h0 <;> [simp [h0] at hm; exact h0]
  have hi : m / L < K := by rw [Nat.div_lt_iff_lt_mul hL]; exact hm
  refine allR_sound _ L f (h _ hi) m (Nat.div_mul_le_self m L) ?_
  have := Nat.lt_div_mul_add (a := m) hL
  omega

theorem testBit_ofBits : ∀ (l : List Bool) (k : ℕ), (ofBits l).testBit k = l.getD k false
  | [], k => by simp [ofBits]
  | b :: l, 0 => by simp [ofBits, Nat.testBit_bit_zero]
  | b :: l, k + 1 => by
    have := testBit_ofBits l k
    simp only [ofBits, List.foldr_cons] at this ⊢
    rw [Nat.testBit_bit_succ]; simpa using this

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: l => by
    have := ofBits_lt l
    simp only [ofBits, List.foldr_cons, List.length_cons] at this ⊢
    rw [Nat.bit_val, pow_succ]
    cases b <;> simp <;> omega

theorem rgN_ofBits (n : ℕ) (l : List Bool) : rgN n (ofBits l) = rgL n l := by
  funext i j
  simp only [rgN, rgL, testBit_ofBits]

theorem rgL5 (r : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) : rgL 5 (Lr 5 r) = r := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hi _).symm | exact hs _ _

theorem rgL6 (r : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) : rgL 6 (Lr 6 r) = r := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hi _).symm | exact hs _ _

theorem Lr_len5 (r : Fin 5 → Fin 5 → Bool) : (Lr 5 r).length = 10 := rfl
theorem Lr_len6 (r : Fin 6 → Fin 6 → Bool) : (Lr 6 r).length = 15 := rfl

/-- from a full mask check to a relation -/
theorem of_all {n N t1 t2 : ℕ} (hall : ∀ m < 2 ^ N, Q2 n t1 t2 m = true) (r : Fin n → Fin n → Bool)
    (hr : rgL n (Lr n r) = r) (hl : (Lr n r).length = N) :
    (t1 ≤ cntL n r → triB n r = true) ∧ (t2 ≤ cntL n r → k5mB n r = true) := by
  have h := hall (ofBits (Lr n r)) (hl ▸ ofBits_lt _)
  simp only [Q2, rgN_ofBits, hr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨fun ht => h.1.resolve_left (not_not.2 ht), fun ht => h.2.resolve_left (not_not.2 ht)⟩

theorem triB_spec {n : ℕ} {r : Fin n → Fin n → Bool} (h : triB n r = true) :
    ∃ i j k, r i j = true ∧ r i k = true ∧ r j k = true := by
  simp only [triB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, and_assoc] at h
  obtain ⟨i, j, k, h1, h2, h3⟩ := h
  exact ⟨i, j, k, h1, h2, h3⟩

theorem k5mB_spec {n : ℕ} {r : Fin n → Fin n → Bool} (h : k5mB n r = true) :
    ∃ a0 a1 a2 a3 a4, r a0 a1 = true ∧ r a0 a2 = true ∧ r a0 a3 = true ∧ r a0 a4 = true ∧ r a1 a2 = true ∧
      r a1 a3 = true ∧ r a1 a4 = true ∧ r a2 a3 = true ∧ r a2 a4 = true ∧ a3 ≠ a4 := by
  simp only [k5mB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨a0, a1, h01, a2, h02, h12, a3, h03, h13, h23, a4, h04, h14, h24, h34⟩ := h
  exact ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩

/-- `cntL` of an adjacency relation is twice the edge count -/
theorem cnt2_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    cntL n (fun i j => decide (H.Adj i j)) = 2 * #H.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  unfold cntL
  rw [← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_def, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp

end K4D9R.Dense
end
