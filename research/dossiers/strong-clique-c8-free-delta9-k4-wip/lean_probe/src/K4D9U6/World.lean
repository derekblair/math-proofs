module

public import K4D9U6.UPathS

/-!
K4D9U6.World — soundness item S4 (LEAN_PLAN rev 16; K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
`Hyp`: the (4,3) cell setting of PROOF §P for a concrete vector (q, cq, F, m): G ⊇ C strong clique, G C8-free, Δ ≤ 9,
U = uu 0..3 with G[U] = K4 − F, Q = e 0..q−1 with C[Q] = cq, Q ∩ U = ∅, and n_x = |N^C(uu x) − U| ≥ m_x.
Connector bounds: X x y := N_out(x) ∩ N_out(y) has |X x y| ≥ rB F m x y (SL + triple pigeonhole, PROOF §N 1–2).
-/

@[expose] public section
namespace K4D9U6
open SimpleGraph K4D9C6 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Uset (uu : Nat → V) : Finset V := (Finset.range 6).image uu

/-- the U-only part of the cell setting (used by the connector bounds and the U-cycle rule) -/
structure HypU (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj] (uu : Nat → V)
    (F : List (Nat × Nat)) (m : List Nat) : Prop where
  sc : SC G C
  free : ¬ cycleGraph 8 ⊑ G
  deg : ∀ v, G.degree v ≤ 9
  uinj : ∀ x < 6, ∀ y < 6, uu x = uu y → x = y
  gU : ∀ x < 6, ∀ y < 6, x ≠ y → (G.Adj (uu x) (uu y) ↔ isF F x y = false)
  Fdeg : ∀ v < 6, dF F v = ((List.range 6).filter fun w => w != v && isF F v w).length
  nbig : ∀ x < 6, m.getD x 0 ≤ ((C.neighborFinset (uu x)) \ Uset uu).card

structure Hyp (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj] (uu e : Nat → V) (q : Nat)
    (cq F : List (Nat × Nat)) (m : List Nat) : Prop where
  sc : SC G C
  free : ¬ cycleGraph 8 ⊑ G
  deg : ∀ v, G.degree v ≤ 9
  uinj : ∀ x < 6, ∀ y < 6, uu x = uu y → x = y
  einj : ∀ a < q, ∀ b < q, e a = e b → a = b
  ue : ∀ x < 6, ∀ a < q, uu x ≠ e a
  gU : ∀ x < 6, ∀ y < 6, x ≠ y → (G.Adj (uu x) (uu y) ↔ isF F x y = false)
  cQ : ∀ a < q, ∀ b < q, (C.Adj (e a) (e b) ↔ adjQ cq a b = true)
  cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q
  Fdeg : ∀ v < 6, dF F v = ((List.range 6).filter fun w => w != v && isF F v w).length
  nbig : ∀ x < 6, m.getD x 0 ≤ ((C.neighborFinset (uu x)) \ Uset uu).card

variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

theorem Hyp.toU (H : Hyp G C uu e q cq F m) : HypU G C uu F m :=
  ⟨H.sc, H.free, H.deg, H.uinj, H.gU, H.Fdeg, H.nbig⟩

/-- outside G-neighbours of uu x -/
def NO (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) (x : Nat) : Finset V := G.neighborFinset (uu x) \ Uset uu

/-- connector set of the pair x y -/
def XS (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) (x y : Nat) : Finset V := NO G uu x ∩ NO G uu y

theorem mem_Uset {uu : Nat → V} {z : V} : z ∈ Uset uu ↔ ∃ w < 6, uu w = z := by
  simp [Uset]

theorem XS_adj (x y : Nat) (z : V) (h : z ∈ XS G uu x y) : G.Adj (uu x) z ∧ G.Adj z (uu y) := by
  simp only [XS, NO, mem_inter, mem_sdiff, mem_neighborFinset] at h
  exact ⟨h.1.1, h.2.1.symm⟩

theorem XS_U (x y : Nat) (z : V) (h : z ∈ XS G uu x y) : ∀ w < 6, z ≠ uu w := by
  intro w hw e
  simp only [XS, NO, mem_inter, mem_sdiff] at h
  exact h.1.2 (mem_Uset.2 ⟨w, hw, e.symm⟩)

/-- SL (PROOF §N 1): an F-pair has ≥ min(m_x, m_y) − 2 outside common neighbours -/
theorem XS_sl (H : HypU G C uu F m) (x y : Nat) (hx : x < 6) (hy : y < 6) (hxy : x ≠ y)
    (hF : isF F x y = true) : min (m.getD x 0) (m.getD y 0) - 2 ≤ (XS G uu x y).card := by
  apply Decidable.byContradiction
  intro hlt
  have hn : ¬ G.Adj (uu x) (uu y) := by
    intro ha; have := (H.gU x hx y hy hxy).1 ha; rw [hF] at this; exact absurd this (by decide)
  have hne : uu x ≠ uu y := fun h => hxy (H.uinj x hx y hy h)
  let A := (C.neighborFinset (uu x) \ Uset uu) \ XS G uu x y
  let B := (C.neighborFinset (uu y) \ Uset uu) \ XS G uu x y
  have hCG : ∀ a b, C.Adj a b → G.Adj a b := fun a b h => H.sc.1 h
  have hA : ∀ a ∈ A, C.Adj (uu x) a ∧ ¬ G.Adj a (uu y) := by
    intro a ha
    simp only [A, mem_sdiff, mem_neighborFinset] at ha
    refine ⟨ha.1.1, fun hay => ha.2 ?_⟩
    simp only [XS, NO, mem_inter, mem_sdiff, mem_neighborFinset]
    exact ⟨⟨hCG _ _ ha.1.1, ha.1.2⟩, ⟨hay.symm, ha.1.2⟩⟩
  have hB : ∀ b ∈ B, C.Adj (uu y) b ∧ ¬ G.Adj b (uu x) := by
    intro b hb
    simp only [B, mem_sdiff, mem_neighborFinset] at hb
    refine ⟨hb.1.1, fun hbx => hb.2 ?_⟩
    simp only [XS, NO, mem_inter, mem_sdiff, mem_neighborFinset]
    exact ⟨⟨hbx.symm, hb.1.2⟩, ⟨hCG _ _ hb.1.1, hb.1.2⟩⟩
  have hA3 : 2 < A.card := by
    have h1 := card_le_card_sdiff_add_card (s := C.neighborFinset (uu x) \ Uset uu) (t := XS G uu x y)
    have h2 := H.nbig x hx
    have : min (m.getD x 0) (m.getD y 0) ≤ m.getD x 0 := Nat.min_le_left _ _
    simp only [A]; omega
  have hB3 : 2 < B.card := by
    have h1 := card_le_card_sdiff_add_card (s := C.neighborFinset (uu y) \ Uset uu) (t := XS G uu x y)
    have h2 := H.nbig y hy
    have : min (m.getD x 0) (m.getD y 0) ≤ m.getD y 0 := Nat.min_le_right _ _
    simp only [B]; omega
  exact H.free (sl G C H.sc (uu x) (uu y) hne hn A B hA hB hA3 hB3)

theorem cSL_le (H : HypU G C uu F m) (x y : Nat) (hx : x < 6) (hy : y < 6) (hxy : x ≠ y) :
    cSL F m x y ≤ (XS G uu x y).card := by
  unfold cSL
  split
  · exact XS_sl H x y hx hy hxy (by assumption)
  · exact Nat.zero_le _

/-- |N_out(v)| ≤ cap_v -/
theorem NO_cap (H : HypU G C uu F m) (v : Nat) (hv : v < 6) : (NO G uu v).card ≤ capU F v := by
  have hsplit := card_sdiff_add_card_inter (G.neighborFinset (uu v)) (Uset uu)
  have hdeg := H.deg (uu v)
  rw [← card_neighborFinset_eq_degree] at hdeg
  let S := (List.range 6).filter fun w => w != v && !isF F v w
  have hsub : (S.toFinset.image uu) ⊆ G.neighborFinset (uu v) ∩ Uset uu := by
    intro z hz
    simp only [mem_image, List.mem_toFinset, S, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
      ne_eq, Bool.not_eq_true'] at hz
    obtain ⟨w, ⟨hw, hwv, hF⟩, rfl⟩ := hz
    refine mem_inter.2 ⟨?_, mem_Uset.2 ⟨w, hw, rfl⟩⟩
    rw [mem_neighborFinset]
    exact (H.gU v hv w hw (Ne.symm hwv)).2 hF
  have hinj : (S.toFinset.image uu).card = S.toFinset.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have ha' := List.mem_toFinset.1 (Finset.mem_coe.1 ha)
    have hb' := List.mem_toFinset.1 (Finset.mem_coe.1 hb)
    simp only [S, List.mem_filter, List.mem_range] at ha' hb'
    exact H.uinj a ha'.1 b hb'.1 hab
  have hS : S.toFinset.card = S.length := List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  have hcount : S.length + dF F v = 5 := by
    rw [H.Fdeg v hv]
    have hsum : ∀ (l : List Nat), (l.filter fun w => w != v && !isF F v w).length +
        (l.filter fun w => w != v && isF F v w).length = (l.filter fun w => w != v).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons]
        by_cases hav : a = v
        · simp [hav] at ih ⊢; exact ih
        · cases hf : isF F v a <;> simp [hav, hf] at ih ⊢ <;> omega
    have := hsum (List.range 6)
    have h3 : ((List.range 6).filter fun w => w != v).length = 5 := by
      have h4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
      rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [S]; omega
  have := card_le_card hsub
  unfold capU NO
  omega

theorem foldl_le_of (P : Nat → Bool) (g : Nat → Nat) (T : Nat) : ∀ (l : List Nat) (init : Nat), init ≤ T →
    (∀ v ∈ l, P v = true → g v ≤ T) → l.foldl (fun best v => if P v then max best (g v) else best) init ≤ T := by
  intro l
  induction l with
  | nil => intro init h _; exact h
  | cons a l ih =>
    intro init h hg
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact Nat.max_le.2 ⟨h, hg a (by simp) (by assumption)⟩
      · exact h
    · exact fun v hv hp => hg v (List.mem_cons_of_mem _ hv) hp

/-- connector bound: |X x y| ≥ rB F m x y (PROOF §N 1–2) -/
theorem XS_rB (H : HypU G C uu F m) (x y : Nat) (hx : x < 6) (hy : y < 6) (hxy : x ≠ y) :
    rB F m x y ≤ (XS G uu x y).card := by
  unfold rB
  apply foldl_le_of _ _ _ _ _ (cSL_le H x y hx hy hxy)
  intro v hv hP
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hP
  obtain ⟨⟨⟨hvx, hvy⟩, hxv⟩, hyv⟩ := hP
  have hv4 := List.mem_range.1 hv
  have h1 := XS_sl H x v hx hv4 (Ne.symm hvx) hxv
  have h2 := XS_sl H y v hy hv4 (Ne.symm hvy) hyv
  have hcap := NO_cap H v hv4
  have hsub : XS G uu x v ∪ XS G uu y v ⊆ NO G uu v := by
    intro z hz
    rcases mem_union.1 hz with hz | hz <;> exact (mem_inter.1 hz).2
  have hint : XS G uu x v ∩ XS G uu y v ⊆ XS G uu x y := by
    intro z hz
    simp only [XS, mem_inter] at hz ⊢
    exact ⟨hz.1.1, hz.2.1⟩
  have hu := card_union_add_card_inter (XS G uu x v) (XS G uu y v)
  have h3 := card_le_card hsub
  have h4 := card_le_card hint
  have e1 : cSL F m x v = min (m.getD x 0) (m.getD v 0) - 2 := by simp [cSL, hxv]
  have e2 : cSL F m y v = min (m.getD y 0) (m.getD v 0) - 2 := by simp [cSL, hyv]
  rw [e1, e2]
  omega

end K4D9U6
end
