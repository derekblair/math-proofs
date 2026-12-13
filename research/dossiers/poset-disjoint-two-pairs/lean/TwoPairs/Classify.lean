import TwoPairs.Count
import Mathlib.Data.Fin.VecNotation

/-!
# Soundness of the census classifier

`classify_sound`: if the kernel-evaluated `Census.classify` returns `true` on a profile, then the
profile has a balanced pair (`HasBal`).

The six interleavings of `b₁b₂` and `c₁c₂` split the gap model `X l u` into six parts; the part
of the interleaving `σ` is in bijection with the weakly increasing 4-tuples in the box
`∏ [l_{σ i}, u_{σ i}]`, which `cnt4` counts (`card_mono4`).  Hence `ext l u = total …`
(`ext_eq_total`), and the cross-pair numerators are the corresponding partial sums.  A chain
numerator `#{g_q ≤ m}` is the total count of the profile with `u_q` replaced by `m`.
-/

namespace TwoPairs

open Finset Census

/-! ### The six interleavings -/

/-- One part of the gap model (`κ = a`, `K = b`) is a box of weakly increasing 4-tuples,
read in the interleaving order `p0 p1 p2 p3`. -/
theorem card_part {l u : Fin 4 → ℕ} {a b : ℕ} (p0 p1 p2 p3 : Fin 4)
    (G : ℕ × ℕ × ℕ × ℕ → Fin 4 → ℕ)
    (hV : ∀ g : Fin 4 → ℕ, Valid a b g ↔ g p0 ≤ g p1 ∧ g p1 ≤ g p2 ∧ g p2 ≤ g p3)
    (hG : ∀ h, G h p0 = h.1 ∧ G h p1 = h.2.1 ∧ G h p2 = h.2.2.1 ∧ G h p3 = h.2.2.2)
    (hGi : ∀ g : Fin 4 → ℕ, G (g p0, g p1, g p2, g p3) = g)
    (hcov : ∀ i : Fin 4, i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3) :
    #((X l u).filter (fun x => x.1 = a ∧ x.2.1 = b)) =
      #((Icc (l p0) (u p0) ×ˢ Icc (l p1) (u p1) ×ˢ Icc (l p2) (u p2) ×ˢ Icc (l p3) (u p3)).filter
        (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2)) := by
  refine card_nbij' (fun x => (x.2.2 p0, x.2.2 p1, x.2.2 p2, x.2.2 p3)) (fun h => (a, b, G h))
    ?_ ?_ ?_ ?_
  · rintro ⟨κ, K, g⟩ hx
    rw [mem_coe, mem_filter, mem_X] at hx
    obtain ⟨⟨hb, hv⟩, h1, h2⟩ := hx
    dsimp only at h1 h2 hv hb
    subst h1 h2
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc,
      mem_Icc]
    exact ⟨⟨hb p0, hb p1, hb p2, hb p3⟩, (hV g).1 hv⟩
  · rintro ⟨h0, h1, h2, h3⟩ hh
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc,
      mem_Icc] at hh
    rw [mem_coe, mem_filter, mem_X]
    obtain ⟨e0, e1, e2, e3⟩ := hG (h0, h1, h2, h3)
    dsimp only at e0 e1 e2 e3 ⊢
    refine ⟨⟨fun i => ?_, (hV _).2 ?_⟩, rfl, rfl⟩
    · rcases hcov i with rfl | rfl | rfl | rfl
      · rw [e0]; exact hh.1.1
      · rw [e1]; exact hh.1.2.1
      · rw [e2]; exact hh.1.2.2.1
      · rw [e3]; exact hh.1.2.2.2
    · rw [e0, e1, e2, e3]; exact hh.2
  · rintro ⟨κ, K, g⟩ hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨-, h1, h2⟩ := hx
    dsimp only at h1 h2
    subst h1 h2
    dsimp only
    rw [hGi]
  · rintro ⟨h0, h1, h2, h3⟩ -
    obtain ⟨e0, e1, e2, e3⟩ := hG (h0, h1, h2, h3)
    dsimp only at e0 e1 e2 e3 ⊢
    rw [e0, e1, e2, e3]

/-- The interleaving class `(κ, K)` of a gap-model extension. -/
def ilv (x : Ext) : ℕ × ℕ := (x.1, x.2.1)

/-- The six interleavings `b₁b₂c₁c₂, b₁c₁b₂c₂, b₁c₁c₂b₂, c₁b₁b₂c₂, c₁b₁c₂b₂, c₁c₂b₁b₂`. -/
def S6 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)}

theorem ilv_mem {l u : Fin 4 → ℕ} {x : Ext} (hx : x ∈ X l u) : ilv x ∈ S6 := by
  obtain ⟨κ, K, g⟩ := x
  have hv := (mem_X'.1 hx).2.2.2.2
  unfold Valid at hv
  simp only [S6, ilv, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

theorem sum_S6 (f : ℕ × ℕ → ℕ) :
    ∑ s ∈ S6, f s = f (0, 0) + f (0, 1) + f (0, 2) + f (1, 1) + f (1, 2) + f (2, 2) := by
  simp [S6, add_assoc]

/-- The number of extensions in the interleaving class `s`. -/
def part (l u : Fin 4 → ℕ) (s : ℕ × ℕ) : ℕ := #((X l u).filter (fun x => ilv x = s))

/-- Counting an event that depends only on the interleaving. -/
theorem num_ilv (l u : Fin 4 → ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    num l u (fun x => P (ilv x)) = ∑ s ∈ S6, if P s then part l u s else 0 := by
  unfold num part
  rw [card_eq_sum_card_fiberwise (f := ilv) (t := S6)
    (fun x hx => ilv_mem (mem_filter.1 (mem_coe.1 hx)).1)]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, rfl⟩; exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, h⟩, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x hx rfl
    exact h (mem_filter.1 hx).2

theorem part_eq (l u : Fin 4 → ℕ) (a b : ℕ) :
    part l u (a, b) = #((X l u).filter (fun x => x.1 = a ∧ x.2.1 = b)) := by
  unfold part ilv
  congr 1

theorem part00 (l u : Fin 4 → ℕ) :
    part l u (0, 0) = cnt4 (l 0) (l 1) (l 2) (l 3) (u 0) (u 1) (u 2) (u 3) := by
  rw [part_eq, ← card_mono4]
  exact card_part 0 1 2 3 (fun h => ![h.1, h.2.1, h.2.2.1, h.2.2.2])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

theorem part01 (l u : Fin 4 → ℕ) :
    part l u (0, 1) = cnt4 (l 0) (l 2) (l 1) (l 3) (u 0) (u 2) (u 1) (u 3) := by
  rw [part_eq, ← card_mono4]
  exact card_part 0 2 1 3 (fun h => ![h.1, h.2.2.1, h.2.1, h.2.2.2])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

theorem part02 (l u : Fin 4 → ℕ) :
    part l u (0, 2) = cnt4 (l 0) (l 2) (l 3) (l 1) (u 0) (u 2) (u 3) (u 1) := by
  rw [part_eq, ← card_mono4]
  exact card_part 0 2 3 1 (fun h => ![h.1, h.2.2.2, h.2.1, h.2.2.1])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

theorem part11 (l u : Fin 4 → ℕ) :
    part l u (1, 1) = cnt4 (l 2) (l 0) (l 1) (l 3) (u 2) (u 0) (u 1) (u 3) := by
  rw [part_eq, ← card_mono4]
  exact card_part 2 0 1 3 (fun h => ![h.2.1, h.2.2.1, h.1, h.2.2.2])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

theorem part12 (l u : Fin 4 → ℕ) :
    part l u (1, 2) = cnt4 (l 2) (l 0) (l 3) (l 1) (u 2) (u 0) (u 3) (u 1) := by
  rw [part_eq, ← card_mono4]
  exact card_part 2 0 3 1 (fun h => ![h.2.1, h.2.2.2, h.1, h.2.2.1])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

theorem part22 (l u : Fin 4 → ℕ) :
    part l u (2, 2) = cnt4 (l 2) (l 3) (l 0) (l 1) (u 2) (u 3) (u 0) (u 1) := by
  rw [part_eq, ← card_mono4]
  exact card_part 2 3 0 1 (fun h => ![h.2.2.1, h.2.2.2, h.1, h.2.1])
    (fun g => by unfold Valid; omega) (fun h => ⟨rfl, rfl, rfl, rfl⟩)
    (fun g => by funext i; fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)

/-! ### Totals and numerators -/

theorem ext_eq_parts (l u : Fin 4 → ℕ) :
    ext l u = part l u (0, 0) + part l u (0, 1) + part l u (0, 2) + part l u (1, 1) +
      part l u (1, 2) + part l u (2, 2) := by
  have h := num_ilv l u (fun _ => True)
  simp only [↓reduceIte, sum_S6] at h
  rw [← h, num_true]

/-- **The total count** (Lemma 2.2 + Proposition 5.1): `ext l u` is the census `total`. -/
theorem ext_eq_total (l u : Fin 4 → ℕ) :
    ext l u = total (l 0) (l 1) (l 2) (l 3) (u 0) (u 1) (u 2) (u 3) := by
  rw [ext_eq_parts, part00, part01, part02, part11, part12, part22]; rfl

theorem num_b1c1 (l u : Fin 4 → ℕ) :
    num l u (fun x => x.1 = 0) = part l u (0, 0) + part l u (0, 1) + part l u (0, 2) := by
  have h := num_ilv l u (fun s => s.1 = 0)
  simp only [sum_S6] at h
  exact h.trans (by simp)

theorem num_b1c2 (l u : Fin 4 → ℕ) :
    num l u (fun x => x.1 ≤ 1) = part l u (0, 0) + part l u (0, 1) + part l u (0, 2) +
      part l u (1, 1) + part l u (1, 2) := by
  have h := num_ilv l u (fun s => s.1 ≤ 1)
  simp only [sum_S6] at h
  exact h.trans (by simp)

theorem num_b2c1 (l u : Fin 4 → ℕ) : num l u (fun x => x.2.1 = 0) = part l u (0, 0) := by
  have h := num_ilv l u (fun s => s.2 = 0)
  simp only [sum_S6] at h
  exact h.trans (by simp)

theorem num_b2c2 (l u : Fin 4 → ℕ) :
    num l u (fun x => x.2.1 ≤ 1) = part l u (0, 0) + part l u (0, 1) + part l u (1, 1) := by
  have h := num_ilv l u (fun s => s.2 ≤ 1)
  simp only [sum_S6] at h
  exact h.trans (by simp)

/-- A chain numerator `#{g_q ≤ m}` is the total count of the profile with `u_q` lowered to `m`. -/
theorem num_le_eq_ext (l u : Fin 4 → ℕ) (q : Fin 4) {m : ℕ} (hm : m ≤ u q) :
    num l u (fun x => x.2.2 q ≤ m) = ext l (Function.update u q m) := by
  unfold num ext
  congr 1
  ext x
  simp only [mem_filter, mem_X, Function.update_apply]
  constructor
  · rintro ⟨⟨hb, hv⟩, hq⟩
    refine ⟨fun i => ?_, hv⟩
    by_cases hi : i = q
    · subst hi; simp only [ite_true]; exact ⟨(hb i).1, hq⟩
    · simp only [hi, ite_false]; exact hb i
  · rintro ⟨hb, hv⟩
    have hq := hb q
    simp only [ite_true] at hq
    refine ⟨⟨fun i => ?_, hv⟩, hq.2⟩
    by_cases hi : i = q
    · subst hi; exact ⟨hq.1, hq.2.trans hm⟩
    · have := hb i; simp only [hi, ite_false] at this; exact this

/-! ### Soundness -/

theorem bal_iff (e x : ℕ) : bal e x = true ↔ Bal e x := by
  simp only [bal, Bal, Bool.and_eq_true, Nat.ble_eq]

theorem chainOk_sound {F : ℕ → ℕ} {e lo hi : ℕ} (h : chainOk F e lo hi = true) :
    ∃ m, lo ≤ m ∧ m < hi ∧ Bal e (F m) := by
  unfold chainOk chainAt at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨_, h.1.1, h.1.2, (bal_iff _ _).1 h.2⟩

/-- A chain test of `classify` that succeeds yields a balanced chain pair. -/
theorem hasBal_of_chain (l u : Fin 4 → ℕ) (q : Fin 4)
    (h : chainOk (fun m => ext l (Function.update u q m)) (ext l u) (l q) (u q) = true) :
    HasBal l u := by
  obtain ⟨m, h1, h2, hb⟩ := chainOk_sound h
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, m, h1, h2, ?_⟩)))
  rwa [num_le_eq_ext l u q h2.le]

theorem update0 (l u : Fin 4 → ℕ) (m : ℕ) :
    ext l (Function.update u 0 m) = total (l 0) (l 1) (l 2) (l 3) m (u 1) (u 2) (u 3) := by
  rw [ext_eq_total]; rfl

theorem update1 (l u : Fin 4 → ℕ) (m : ℕ) :
    ext l (Function.update u 1 m) = total (l 0) (l 1) (l 2) (l 3) (u 0) m (u 2) (u 3) := by
  rw [ext_eq_total]; rfl

theorem update2 (l u : Fin 4 → ℕ) (m : ℕ) :
    ext l (Function.update u 2 m) = total (l 0) (l 1) (l 2) (l 3) (u 0) (u 1) m (u 3) := by
  rw [ext_eq_total]; rfl

theorem update3 (l u : Fin 4 → ℕ) (m : ℕ) :
    ext l (Function.update u 3 m) = total (l 0) (l 1) (l 2) (l 3) (u 0) (u 1) (u 2) m := by
  rw [ext_eq_total]; rfl

/-- **Soundness of the classifier**: `classify = true` certifies a balanced pair. -/
theorem classify_sound (l u : Fin 4 → ℕ)
    (h : classify (l 0) (l 1) (l 2) (l 3) (u 0) (u 1) (u 2) (u 3) = true) : HasBal l u := by
  have he := ext_eq_parts l u
  have h1 := num_b1c1 l u
  have h2 := num_b1c2 l u
  have h3 := num_b2c1 l u
  have h4 := num_b2c2 l u
  simp only [part00, part01, part02, part11, part12, part22] at he h1 h2 h3 h4
  unfold classify classify2 classify3 at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (by rw [he, h1]; exact (bal_iff _ _).1 h)
  · refine Or.inr (Or.inl ?_)
    rw [he, h2]
    have := (bal_iff _ _).1 h
    convert this using 2
    omega
  · exact Or.inr (Or.inr (Or.inl (by rw [he, h3]; exact (bal_iff _ _).1 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [he, h4]; exact (bal_iff _ _).1 h))))
  · apply hasBal_of_chain l u 0
    simp only [update0, he]; exact h
  · apply hasBal_of_chain l u 1
    simp only [update1, he]; exact h
  · apply hasBal_of_chain l u 2
    simp only [update2, he]; exact h
  · apply hasBal_of_chain l u 3
    simp only [update3, he]; exact h

end TwoPairs
