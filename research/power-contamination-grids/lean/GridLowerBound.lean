import Mathlib

/-!
General lower bound for power contamination on grids (Mehiri–Nadji rules (a)–(h)):
every contaminating set of the `n × m` grid has at least `(n+m+2)/4` cells.
Stability lemma (unions of boxes at pairwise Chebyshev distance ≥ 3 are closed) + box merging.
-/

noncomputable section
open Classical

namespace PCBox

def Threat (C : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  (1 ≤ i ∧ 1 ≤ j ∧ C (i-1) (j-1) ∧ C (i+1) (j+1)) ∨   -- (a)
  (1 ≤ i ∧ 1 ≤ j ∧ C (i+1) (j-1) ∧ C (i-1) (j+1)) ∨   -- (b)
  (1 ≤ i ∧ C (i-1) j ∧ C (i+1) j) ∨                   -- (c)
  (1 ≤ j ∧ C i (j-1) ∧ C i (j+1)) ∨                   -- (d)
  (1 ≤ i ∧ 1 ≤ j ∧ C i (j-1) ∧ C (i-1) j) ∨           -- (e)
  (1 ≤ j ∧ C i (j-1) ∧ C (i+1) j) ∨                   -- (f)
  (C (i+1) j ∧ C i (j+1)) ∨                           -- (g)
  (1 ≤ i ∧ C (i-1) j ∧ C i (j+1))                     -- (h)

/-- `C` is closed under contamination inside the `n × m` grid. -/
def Closed (n m : ℕ) (C : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, i < n → j < m → Threat C i j → C i j

def InS {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < m), ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)) ∈ S

/-- The final contaminated set of Algorithm 1: the least closed set containing `S`. -/
def Contam {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Prop, (∀ a b, InS S a b → C a b) → Closed n m C → C i j

def Contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ p : Fin n × Fin m, Contam S p.1 p.2

theorem Threat_mono {C D : ℕ → ℕ → Prop} (hCD : ∀ a b, C a b → D a b) {i j : ℕ}
    (h : Threat C i j) : Threat D i j := by
  unfold Threat at *
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h3, h4⟩ | ⟨h1, h3, h4⟩
  · exact Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCD _ _ h3, hCD _ _ h4⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))))))

theorem contam_closed {n m : ℕ} (S : Finset (Fin n × Fin m)) : Closed n m (Contam S) := by
  intro i j hi hj hT C hS hC
  exact hC i j hi hj (Threat_mono (fun a b h => h C hS hC) hT)

theorem InS_contam {n m : ℕ} (S : Finset (Fin n × Fin m)) {a b : ℕ} (h : InS S a b) :
    Contam S a b := fun _ hS _ => hS a b h

theorem InS_bound {n m : ℕ} {S : Finset (Fin n × Fin m)} {a b : ℕ} (h : InS S a b) :
    a < n ∧ b < m := by
  obtain ⟨ha, hb, -⟩ := h; exact ⟨ha, hb⟩

/-- axis-parallel box `[r1,r2] × [c1,c2]` -/
structure Box where
  r1 : ℕ
  r2 : ℕ
  c1 : ℕ
  c2 : ℕ
deriving DecidableEq

def Box.wf (B : Box) : Prop := B.r1 ≤ B.r2 ∧ B.c1 ≤ B.c2
def Box.mem (B : Box) (i j : ℕ) : Prop := B.r1 ≤ i ∧ i ≤ B.r2 ∧ B.c1 ≤ j ∧ j ≤ B.c2
/-- weight = height + width + 2 -/
def Box.wt (B : Box) : ℕ := (B.r2 + 1 - B.r1) + (B.c2 + 1 - B.c1) + 2
/-- Chebyshev distance at least 3 -/
def far (B B' : Box) : Prop :=
  B.r2 + 3 ≤ B'.r1 ∨ B'.r2 + 3 ≤ B.r1 ∨ B.c2 + 3 ≤ B'.c1 ∨ B'.c2 + 3 ≤ B.c1
def merge (B B' : Box) : Box := ⟨min B.r1 B'.r1, max B.r2 B'.r2, min B.c1 B'.c1, max B.c2 B'.c2⟩

def U (bs : List Box) (i j : ℕ) : Prop := ∃ B ∈ bs, B.mem i j

theorem merge_wt {B B' : Box} (h : B.wf) (h' : B'.wf) (hn : ¬ far B B') :
    (merge B B').wt ≤ B.wt + B'.wt := by
  unfold far at hn; unfold Box.wf at h h'
  simp only [Box.wt, merge]
  omega

/-- **Stability lemma.** -/
theorem stable (n m : ℕ) (bs : List Box) (hsep : ∀ B ∈ bs, ∀ B' ∈ bs, B = B' ∨ far B B') :
    Closed n m (U bs) := by
  intro i j _ _ hT
  have key : ∀ (p1 q1 p2 q2 : ℕ),
      (∀ B : Box, B.mem p1 q1 → B.mem p2 q2 → B.mem i j) →
      (∀ B B' : Box, B.mem p1 q1 → B'.mem p2 q2 → far B B' → False) →
      U bs p1 q1 → U bs p2 q2 → U bs i j := by
    intro p1 q1 p2 q2 hsame hfar ⟨B, hB, h1⟩ ⟨B', hB', h2⟩
    rcases hsep B hB B' hB' with rfl | hf
    · exact ⟨B, hB, hsame B h1 h2⟩
    · exact (hfar B B' h1 h2 hf).elim
  rcases hT with ⟨a1, a2, h1, h2⟩ | ⟨a1, a2, h1, h2⟩ | ⟨a1, h1, h2⟩ | ⟨a1, h1, h2⟩ |
    ⟨a1, a2, h1, h2⟩ | ⟨a1, h1, h2⟩ | ⟨h1, h2⟩ | ⟨a1, h1, h2⟩ <;>
  refine key _ _ _ _ ?_ ?_ h1 h2 <;>
  · intro B B'
    try intro B''
    simp only [Box.mem, far] at *
    omega

def wsum (bs : List Box) : ℕ := (bs.map Box.wt).sum

theorem wsum_perm {bs cs : List Box} (h : bs.Perm cs) : wsum bs = wsum cs :=
  (h.map _).sum_eq

/-- **Box merging.** -/
theorem exists_sep (n m : ℕ) : ∀ (bs : List Box), (∀ B ∈ bs, B.wf ∧ B.r2 < n ∧ B.c2 < m) →
    ∃ cs : List Box, (∀ B ∈ cs, B.wf ∧ B.r2 < n ∧ B.c2 < m) ∧ (∀ i j, U bs i j → U cs i j) ∧
      (∀ B ∈ cs, ∀ B' ∈ cs, B = B' ∨ far B B') ∧ wsum cs ≤ wsum bs := by
  intro bs
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | _ len ih =>
    intro hwf
    by_cases hs : ∀ B ∈ bs, ∀ B' ∈ bs, B = B' ∨ far B B'
    · exact ⟨bs, hwf, fun _ _ h => h, hs, le_rfl⟩
    push Not at hs
    obtain ⟨B, hB, B', hB', hne, hnf⟩ := hs
    have hB'e : B' ∈ bs.erase B := (List.mem_erase_of_ne (Ne.symm hne)).mpr hB'
    set rest := (bs.erase B).erase B'
    have hp : bs.Perm (B :: B' :: rest) :=
      (List.perm_cons_erase hB).trans (List.Perm.cons _ (List.perm_cons_erase hB'e))
    have hlen : (merge B B' :: rest).length < len := by
      have := hp.length_eq; simp at this ⊢; omega
    have hrest : ∀ C ∈ rest, C ∈ bs := fun C hC => List.mem_of_mem_erase (List.mem_of_mem_erase hC)
    obtain ⟨w1, g1, g1'⟩ := hwf B hB
    obtain ⟨w2, g2, g2'⟩ := hwf B' hB'
    have hwf' : ∀ C ∈ merge B B' :: rest, C.wf ∧ C.r2 < n ∧ C.c2 < m := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · unfold Box.wf at w1 w2 ⊢; simp only [merge]; omega
      · exact hwf C (hrest C hC)
    obtain ⟨cs, h1, h2, h3, h4⟩ := ih _ hlen (merge B B' :: rest) rfl hwf'
    refine ⟨cs, h1, ?_, h3, ?_⟩
    · intro i j ⟨C, hC, hm⟩
      apply h2
      have hC' := hp.subset hC
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact ⟨merge C B', List.mem_cons_self, by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact ⟨merge B C, List.mem_cons_self, by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      · exact ⟨C, List.mem_cons_of_mem _ hC', hm⟩
    · have e1 : wsum bs = B.wt + B'.wt + wsum rest := by
        rw [wsum_perm hp]; simp [wsum]; ring
      have e2 : wsum (merge B B' :: rest) = (merge B B').wt + wsum rest := by simp [wsum]
      have := merge_wt w1 w2 hnf
      omega

/-- **General lower bound** `γ_c(G(n,m)) ≥ (n+m+2)/4`. -/
theorem lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (S : Finset (Fin n × Fin m))
    (hS : Contaminating S) : n + m + 2 ≤ 4 * S.card := by
  let bs0 : List Box := S.toList.map (fun p => ⟨p.1, p.1, p.2, p.2⟩)
  have hwf0 : ∀ B ∈ bs0, B.wf ∧ B.r2 < n ∧ B.c2 < m := by
    intro B hB
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hB
    exact ⟨⟨le_rfl, le_rfl⟩, p.1.isLt, p.2.isLt⟩
  have hw0 : wsum bs0 = 4 * S.card := by
    simp only [wsum, bs0, List.map_map]
    have : ∀ p ∈ S.toList, (Box.wt ∘ fun p : Fin n × Fin m => (⟨p.1, p.1, p.2, p.2⟩ : Box)) p = 4 := by
      intro p _; simp [Box.wt]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp [mul_comm]
  obtain ⟨cs, hcwf, hcov, hcsep, hcw⟩ := exists_sep n m bs0 hwf0
  have hcl := stable n m cs hcsep
  have hSin : ∀ a b, InS S a b → U cs a b := by
    intro a b ⟨ha, hb, hmem⟩
    apply hcov
    exact ⟨⟨a, a, b, b⟩, List.mem_map.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_toList.mpr hmem, rfl⟩,
      by simp [Box.mem]⟩
  have hall : ∀ i j, i < n → j < m → U cs i j := fun i j hi hj =>
    hS (⟨i, hi⟩, ⟨j, hj⟩) (U cs) hSin hcl
  obtain ⟨B, hB, hB0⟩ := hall 0 0 hn hm
  obtain ⟨w, hr, hc⟩ := hcwf B hB
  have hrow : B.r2 = n - 1 := by
    by_contra hne
    have hlt : B.r2 + 1 < n := by omega
    obtain ⟨B', hB', h'⟩ := hall (B.r2 + 1) 0 hlt hm
    rcases hcsep B hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hcol : B.c2 = m - 1 := by
    by_contra hne
    have hlt : B.c2 + 1 < m := by omega
    obtain ⟨B', hB', h'⟩ := hall 0 (B.c2 + 1) hn hlt
    rcases hcsep B hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hBw : B.wt = n + m + 2 := by
    unfold Box.mem at hB0; simp only [Box.wt]; omega
  have hle : B.wt ≤ wsum cs := List.le_sum_of_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)
  omega

end PCBox

#print axioms PCBox.lower_bound
