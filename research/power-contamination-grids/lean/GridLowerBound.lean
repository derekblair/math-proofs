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


/-! ## Tightness: minimum sets on odd squares are permutation configurations -/

structure PB where
  box : Box
  pts : Finset (ℕ × ℕ)

def Good (x : PB) : Prop :=
  0 < x.pts.card ∧ x.box.r2 = x.box.r1 + 2 * (x.pts.card - 1) ∧
  x.box.c2 = x.box.c1 + 2 * (x.pts.card - 1) ∧
  (∀ p ∈ x.pts, ∃ a b, p.1 = x.box.r1 + 2 * a ∧ p.2 = x.box.c1 + 2 * b ∧
      a < x.pts.card ∧ b < x.pts.card) ∧
  (∀ p ∈ x.pts, ∀ q ∈ x.pts, p.1 = q.1 → p = q) ∧ (∀ p ∈ x.pts, ∀ q ∈ x.pts, p.2 = q.2 → p = q)

def bx (xs : List PB) : List Box := xs.map PB.box
def csum (xs : List PB) : ℕ := (xs.map (fun x => x.pts.card)).sum
def PU (xs : List PB) (p : ℕ × ℕ) : Prop := ∃ x ∈ xs, p ∈ x.pts

def mergeP (x y : PB) : PB := ⟨merge x.box y.box, x.pts ∪ y.pts⟩

theorem tight_cases {A B : Box} (hA : A.wf) (hB : B.wf) (hn : ¬ far A B)
    (he : (merge A B).wt = A.wt + B.wt) :
    (B.r1 = A.r2 + 2 ∨ A.r1 = B.r2 + 2) ∧ (B.c1 = A.c2 + 2 ∨ A.c1 = B.c2 + 2) := by
  unfold far at hn; unfold Box.wf at hA hB
  simp only [Box.wt, merge] at he
  omega

theorem good_wf {x : PB} (h : Good x) : x.box.wf := by
  obtain ⟨_, h1, h2, _⟩ := h; unfold Box.wf; omega

theorem good_merge {x y : PB} (hx : Good x) (hy : Good y) (hn : ¬ far x.box y.box)
    (he : (merge x.box y.box).wt = x.box.wt + y.box.wt) :
    Good (mergeP x y) ∧ (mergeP x y).pts.card = x.pts.card + y.pts.card := by
  obtain ⟨hR, hC⟩ := tight_cases (good_wf hx) (good_wf hy) hn he
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hy
  -- rows of x and y are in disjoint ranges
  have rowsep : ∀ p ∈ x.pts, ∀ q ∈ y.pts, p.1 ≠ q.1 := by
    intro p hp q hq
    obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
    obtain ⟨a', b', qa, qb, ha', hb'⟩ := y3 q hq
    rw [pa, qa]; omega
  have hdisj : Disjoint x.pts y.pts := by
    rw [Finset.disjoint_left]; intro p hp hq; exact rowsep p hp p hq rfl
  have hcard : (x.pts ∪ y.pts).card = x.pts.card + y.pts.card := Finset.card_union_of_disjoint hdisj
  refine ⟨?_, hcard⟩
  simp only [Good, mergeP, merge, hcard]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
      rcases hR with hR | hR <;> rcases hC with hC | hC
      · exact ⟨a, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b + y.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + y.pts.card, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + y.pts.card, b + y.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
    · obtain ⟨a, b, pa, pb, ha, hb⟩ := y3 p hp
      rcases hR with hR | hR <;> rcases hC with hC | hC
      · exact ⟨a + x.pts.card, b + x.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + x.pts.card, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b + x.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact x4 p hp q hq hpq
    · exact absurd hpq (rowsep p hp q hq)
    · exact absurd hpq.symm (rowsep q hq p hp)
    · exact y4 p hp q hq hpq
  · have colsep : ∀ p ∈ x.pts, ∀ q ∈ y.pts, p.2 ≠ q.2 := by
      intro p hp q hq
      obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
      obtain ⟨a', b', qa, qb, ha', hb'⟩ := y3 q hq
      rw [pb, qb]; omega
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact x5 p hp q hq hpq
    · exact absurd hpq (colsep p hp q hq)
    · exact absurd hpq.symm (colsep q hq p hp)
    · exact y5 p hp q hq hpq

theorem exists_sep2 (n m : ℕ) : ∀ (xs : List PB),
    (∀ x ∈ xs, Good x ∧ x.box.r2 < n ∧ x.box.c2 < m) →
    ∃ cs : List PB, (∀ x ∈ cs, x.box.wf ∧ x.box.r2 < n ∧ x.box.c2 < m) ∧
      (∀ i j, U (bx xs) i j → U (bx cs) i j) ∧
      (∀ B ∈ bx cs, ∀ B' ∈ bx cs, B = B' ∨ far B B') ∧ wsum (bx cs) ≤ wsum (bx xs) ∧
      (wsum (bx cs) < wsum (bx xs) ∨
        ((∀ x ∈ cs, Good x) ∧ (∀ p, PU cs p ↔ PU xs p) ∧ csum cs = csum xs)) := by
  intro xs
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ len ih =>
    intro hg
    by_cases hs : ∀ B ∈ bx xs, ∀ B' ∈ bx xs, B = B' ∨ far B B'
    · refine ⟨xs, fun x hx => ⟨good_wf (hg x hx).1, (hg x hx).2⟩, fun _ _ h => h, hs, le_rfl,
        Or.inr ⟨fun x hx => (hg x hx).1, fun _ => Iff.rfl, rfl⟩⟩
    push Not at hs
    obtain ⟨B, hB, B', hB', hne, hnf⟩ := hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hB'
    have hxy : x ≠ y := fun e => hne (by rw [e])
    have hye : y ∈ xs.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
    set rest := (xs.erase x).erase y
    have hp : xs.Perm (x :: y :: rest) :=
      (List.perm_cons_erase hx).trans (List.Perm.cons _ (List.perm_cons_erase hye))
    have hrest : ∀ z ∈ rest, z ∈ xs := fun z hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have hlen : (mergeP x y :: rest).length < len := by
      have := hp.length_eq; simp at this ⊢; omega
    obtain ⟨gx, x1, x2⟩ := hg x hx
    obtain ⟨gy, y1, y2⟩ := hg y hy
    have wx := good_wf gx
    have wy := good_wf gy
    have hmw := merge_wt wx wy hnf
    have e1 : wsum (bx xs) = x.box.wt + y.box.wt + wsum (bx rest) := by
      show wsum (xs.map PB.box) = _
      rw [wsum_perm (hp.map PB.box)]; simp [wsum, bx]; ring
    have e2 : wsum (bx (mergeP x y :: rest)) = (merge x.box y.box).wt + wsum (bx rest) := by
      simp [wsum, bx, mergeP]
    have hcov : ∀ i j, U (bx xs) i j → U (bx (mergeP x y :: rest)) i j := by
      intro i j ⟨C, hC, hm⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hC
      have hz' := hp.subset hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact ⟨merge z.box y.box, by simp [bx, mergeP],
          by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact ⟨merge x.box z.box, by simp [bx, mergeP],
          by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      · exact ⟨z.box, by simp [bx]; exact Or.inr ⟨z, hz', rfl⟩, hm⟩
    have hbd : (merge x.box y.box).r2 < n ∧ (merge x.box y.box).c2 < m := by
      simp only [merge]; omega
    by_cases htight : (merge x.box y.box).wt = x.box.wt + y.box.wt
    · obtain ⟨gm, hmc⟩ := good_merge gx gy hnf htight
      have hg' : ∀ z ∈ mergeP x y :: rest, Good z ∧ z.box.r2 < n ∧ z.box.c2 < m := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨gm, hbd⟩
        · exact hg z (hrest z hz)
      obtain ⟨cs, c1, c2, c3, c4, c5⟩ := ih _ hlen (mergeP x y :: rest) rfl hg'
      refine ⟨cs, c1, fun i j h => c2 i j (hcov i j h), c3, by omega, ?_⟩
      rcases c5 with c5 | ⟨c5, c6, c7⟩
      · left; omega
      · right
        refine ⟨c5, ?_, ?_⟩
        · intro p
          rw [c6]
          constructor
          · rintro ⟨z, hz, hpz⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · rcases Finset.mem_union.mp hpz with h | h
              · exact ⟨x, hx, h⟩
              · exact ⟨y, hy, h⟩
            · exact ⟨z, hrest z hz, hpz⟩
          · rintro ⟨z, hz, hpz⟩
            have hz' := hp.subset hz
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact ⟨mergeP z y, List.mem_cons_self, Finset.mem_union_left _ hpz⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact ⟨mergeP x z, List.mem_cons_self, Finset.mem_union_right _ hpz⟩
            · exact ⟨z, List.mem_cons_of_mem _ hz', hpz⟩
        · rw [c7]
          have : csum xs = x.pts.card + y.pts.card + csum rest := by
            unfold csum; rw [(hp.map _).sum_eq]; simp; ring
          rw [this]; simp [csum, hmc]
    · have hg' : ∀ z ∈ mergeP x y :: rest, z.box.wf ∧ z.box.r2 < n ∧ z.box.c2 < m := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · unfold Box.wf at wx wy ⊢; simp only [mergeP, merge]; omega
        · have := hg z (hrest z hz); exact ⟨good_wf this.1, this.2⟩
      obtain ⟨cs, c1, c2, c3, c4⟩ := exists_sep n m (bx (mergeP x y :: rest))
        (by intro B hB; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hB; exact hg' z hz)
      -- re-wrap boxes as PB with empty point sets
      have hbx : bx (cs.map (fun B => (⟨B, ∅⟩ : PB))) = cs := by
        simp only [bx, List.map_map]; exact List.map_id cs
      refine ⟨cs.map (fun B => ⟨B, ∅⟩), ?_, ?_, ?_, ?_, Or.inl ?_⟩
      · intro z hz; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz; exact c1 B hB
      · intro i j h; rw [hbx]; exact c2 i j (hcov i j h)
      · rw [hbx]; exact c3
      · rw [hbx]; omega
      · rw [hbx]; omega

/-- **Minimum contaminating sets of `G(2k+1,2k+1)` are permutation configurations**: if `|S| = k+1`
then all points have even coordinates and no two share a row or a column. -/
theorem tight_square (k : ℕ) (S : Finset (Fin (2*k+1) × Fin (2*k+1))) (hS : Contaminating S)
    (hcard : S.card = k + 1) :
    (∀ p ∈ S, Even p.1.val ∧ Even p.2.val) ∧ (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) := by
  let f : Fin (2*k+1) × Fin (2*k+1) → ℕ × ℕ := fun p => (p.1.val, p.2.val)
  have finj : Function.Injective f := by
    intro p q h; simp only [f, Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  let xs0 : List PB := S.toList.map (fun p => ⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩)
  have hg0 : ∀ x ∈ xs0, Good x ∧ x.box.r2 < (2*k+1) ∧ x.box.c2 < (2*k+1) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, p.1.isLt, p.2.isLt⟩
    simp only [Good, Finset.card_singleton]
    refine ⟨by norm_num, by simp, by simp, ?_, ?_, ?_⟩
    · intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨0, 0, by simp [f], by simp [f], by norm_num, by norm_num⟩
    · intro q hq r hr _; rw [Finset.mem_singleton] at hq hr; rw [hq, hr]
    · intro q hq r hr _; rw [Finset.mem_singleton] at hq hr; rw [hq, hr]
  have hw0 : wsum (bx xs0) = 4 * S.card := by
    simp only [wsum, bx, xs0, List.map_map]
    have : ∀ p ∈ S.toList, (Box.wt ∘ PB.box ∘ fun p : Fin (2*k+1) × Fin (2*k+1) =>
        (⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩ : PB)) p = 4 := by
      intro p _; simp [Box.wt]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp [mul_comm]
  have hc0 : csum xs0 = S.card := by
    simp only [csum, xs0, List.map_map]
    have : ∀ p ∈ S.toList, ((fun x : PB => x.pts.card) ∘ fun p : Fin (2*k+1) × Fin (2*k+1) =>
        (⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩ : PB)) p = 1 := by
      intro p _; simp
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp
  have hpu0 : ∀ q, PU xs0 q ↔ q ∈ S.image f := by
    intro q
    simp only [PU, xs0, List.mem_map, Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨p, hp, rfl⟩, hq⟩; rw [Finset.mem_singleton] at hq; exact ⟨p, hp, hq.symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, Finset.mem_singleton_self _⟩
  obtain ⟨cs, hcwf, hcov, hcsep, hcw, halt⟩ := exists_sep2 (2*k+1) (2*k+1) xs0 hg0
  have hcl := stable (2*k+1) (2*k+1) (bx cs) hcsep
  have hSin : ∀ a b, InS S a b → U (bx cs) a b := by
    intro a b ⟨ha, hb, hmem⟩
    apply hcov
    refine ⟨⟨a, a, b, b⟩, ?_, by simp [Box.mem]⟩
    simp only [bx, xs0, List.map_map, List.mem_map, Finset.mem_toList]
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hmem, rfl⟩
  have hall : ∀ i j, i < (2*k+1) → j < (2*k+1) → U (bx cs) i j := fun i j hi hj =>
    hS (⟨i, hi⟩, ⟨j, hj⟩) (U (bx cs)) hSin hcl
  obtain ⟨B, hB, hB0⟩ := hall 0 0 (by omega) (by omega)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
  obtain ⟨w, hr, hc⟩ := hcwf x hx
  have hrow : x.box.r2 = (2*k+1) - 1 := by
    by_contra hne
    obtain ⟨B', hB', h'⟩ := hall (x.box.r2 + 1) 0 (by omega) (by omega)
    rcases hcsep x.box hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hcol : x.box.c2 = (2*k+1) - 1 := by
    by_contra hne
    obtain ⟨B', hB', h'⟩ := hall 0 (x.box.c2 + 1) (by omega) (by omega)
    rcases hcsep x.box hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hBw : x.box.wt = (2*k+1) + (2*k+1) + 2 := by unfold Box.mem at hB0; simp only [Box.wt]; omega
  have hle : x.box.wt ≤ wsum (bx cs) := List.le_sum_of_mem (List.mem_map.mpr ⟨x.box, hB, rfl⟩)
  rcases halt with hlt | ⟨hgood, hpu, hcs⟩
  · omega
  have gx := hgood x hx
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gx
  have hr1 : x.box.r1 = 0 := by unfold Box.mem at hB0; omega
  have hc1 : x.box.c1 = 0 := by unfold Box.mem at hB0; omega
  have hxc : x.pts.card = k + 1 := by omega
  -- x.pts ⊆ image of S, and has the same size, so equals it
  have hsub : x.pts ⊆ S.image f := by
    intro q hq; exact (hpu0 q).mp ((hpu q).mp ⟨x, hx, hq⟩)
  have himg : (S.image f).card = k + 1 := by rw [Finset.card_image_of_injective _ finj, hcard]
  have heq : x.pts = S.image f := Finset.eq_of_subset_of_card_le hsub (by rw [himg, hxc])
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    obtain ⟨a, b, pa, pb, -, -⟩ := g3 _ this
    simp only [f] at pa pb
    rw [hr1] at pa; rw [hc1] at pb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩
  · intro p hp q hq hpq
    have h1 : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    have h2 : f q ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hq
    exact finj (g4 _ h1 _ h2 (by simp [f, hpq]))
  · intro p hp q hq hpq
    have h1 : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    have h2 : f q ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hq
    exact finj (g5 _ h1 _ h2 (by simp [f, hpq]))

end PCBox

#print axioms PCBox.lower_bound
#print axioms PCBox.tight_square
