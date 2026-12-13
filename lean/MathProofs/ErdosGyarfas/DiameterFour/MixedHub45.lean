import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.MergedTree
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub45.Certs

/-!
# Mixed hubs (degrees four and five) at order 45 (PR #140, `mixed-hubs/PROOF.md`)

**Theorem** (`MixedHub45.false_of_45`). A finite simple graph of diameter at most four, order `45`,
one vertex `h` of degree four, one vertex `k` of degree five and all other vertices cubic contains
a `C₄` or a `C₈`. Triangles and adjacency between `h` and `k` are allowed.

* `exists_far_two_nbrs`: the closed radius-two balls around `h` and `k` yield a cut bound strictly
  below `2 |W|` across all four cases `dist h k ∈ {1, 2, 3, 4}` (`28 < 44`, `36 < 38`, `32 < 36`,
  `33 < 34`), giving a W-root `x` with two W-neighbours `y ≠ z`.
* `false_of_t0`: if some W-root has `t = 0`, its deficit is `1` (`b₃ = 0, h₃ = 0, b₄ = 1`),
  normalizing to fold `(18, 20)` in branch `C`; the fold gives `b₃ ≥ 1` at `f 3 ∈ W`, forcing
  `t(f 3) = 3`, so both hubs lie in branch `C`'s rim (`Certs.refuted_t0`).
* `false_of_not0`: otherwise every W-root has `t ≥ 1`. At `x` with W-neighbours `y, z`, `b₃ = 1`
  forces `t(x) = 3` and `h₃ = 0`, contradicting `t(y) ≥ 1`; thus `b₃ = 0`. Cases `t ∈ {1, 2, 3}`
  yield five labelled charts (`Certs.refuted_t1`, `Certs.refuted_t2_18_20`, `Certs.refuted_t2_19_20`,
  `Certs.refuted_t3_19`, `Certs.refuted_t3_20`), all six kernel-checked hub-independently.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub45

open SimpleGraph Finset RootedTree TreeChart

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Closed-form `leafAut` bits sending leaf `10 + 4*b` to `10 + 4*b + off` (`off < 4`). -/
private def leafBitsOf (b off : ℕ) : ℕ :=
  let s := off / 2
  let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

/-- Closed-form `fullAut` code sending `(18, 20)` to any valid rim fold `(u, v)`. -/
private def normFoldCode (u v : ℕ) : ℕ :=
  let b := (u - 10) / 4
  let p := match b with | 0 => 3 | 1 => 2 | _ => 0
  let bits := (((u - 10) % 2) <<< 7) ||| (((v - 10) % 2) <<< 8)
  512 * p + bits

private theorem normFoldCode_ok : ∀ u ∈ parents, ∀ v ∈ parents, u < v →
    anc u = anc v → par u ≠ par v →
    (fullAut (normFoldCode u v) 18 = u ∧ fullAut (normFoldCode u v) 20 = v) ∨
    (fullAut (normFoldCode u v) 18 = v ∧ fullAut (normFoldCode u v) 20 = u) := by
  decide +kernel

/-- Closed-form `leafAut` code sending `(10, 18)` to `(uA, lc)` (`uA ∈ 10..13, lc ∈ 18..21`). -/
private def normT1Code (uA lc : ℕ) : ℕ :=
  leafBitsOf 0 (uA - 10) ||| leafBitsOf 2 (lc - 18)

private theorem normT1_ok : ∀ uA ∈ [10, 11, 12, 13], ∀ lc ∈ [18, 19, 20, 21],
    let c := normT1Code uA lc
    c < 512 ∧ fullAut c 10 = uA ∧ fullAut c 18 = lc := by decide +kernel

/-- Closed-form `leafAut` code fixing `10, 18` and sending `(18, 20)` or `(19, 20)` to any branch-C
fold `(u, v)` (`u ∈ {18, 19}, v ∈ {20, 21}`). -/
private def normT2FoldCode (u v : ℕ) : ℕ × (ℕ × ℕ) :=
  (if v = 21 then 256 else 0, (u, 20))

private theorem normT2Fold_ok : ∀ u ∈ [18, 19], ∀ v ∈ [20, 21],
    let r := normT2FoldCode u v
    r.1 < 512 ∧ fullAut r.1 10 = 10 ∧ fullAut r.1 18 = 18 ∧
    r.2 ∈ [(18, 20), (19, 20)] ∧ fullAut r.1 r.2.1 = u ∧ fullAut r.1 r.2.2 = v := by
  decide +kernel

/-- Closed-form `leafAut` code sending `(10, 14, 18, q)` (`q ∈ {19, 20}`) to `(uA, uB, lh, lk)`. -/
private def normT3Code (uA uB lh lk : ℕ) : ℕ × ℕ :=
  let bAB := leafBitsOf 0 (uA - 10) ||| leafBitsOf 1 (uB - 14)
  let c0 := bAB ||| leafBitsOf 2 (lh - 18)
  let s := (lh - 18) / 2
  let c1 := c0 ||| (1 <<< (7 + (1 - s)))
  if fullAut c0 19 == lk then (c0, 19)
  else if fullAut c0 20 == lk then (c0, 20)
  else (c1, 20)

private theorem normT3_ok : ∀ uA ∈ [10, 11, 12, 13], ∀ uB ∈ [14, 15, 16, 17],
    ∀ lh ∈ [18, 19, 20, 21], ∀ lk ∈ [18, 19, 20, 21], lh ≠ lk →
    let r := normT3Code uA uB lh lk
    r.1 < 512 ∧ r.2 ∈ [19, 20] ∧
    fullAut r.1 10 = uA ∧ fullAut r.1 14 = uB ∧
    fullAut r.1 18 = lh ∧ fullAut r.1 r.2 = lk := by decide +kernel

private theorem sum_pairDeg_eq {es : List (ℕ × ℕ)}
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) :
    ∑ l ∈ parents.toFinset, pairDeg es l = 2 * es.length := by
  have hpnd : parents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  rw [List.sum_toFinset _ hpnd]
  induction es with
  | nil => decide
  | cons e rest ih =>
    have he := hvalid e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, 10 ≤ e'.1 ∧ e'.1 < e'.2 ∧ e'.2 < 22 :=
      fun e' he' => hvalid e' (List.mem_cons_of_mem e he')
    have hstep : ∀ l, pairDeg (e :: rest) l =
        (if e.1 = l ∨ e.2 = l then 1 else 0) + pairDeg rest l := by
      intro l; simp only [pairDeg, List.filter_cons]
      by_cases h : e.1 = l ∨ e.2 = l <;> simp [h, Nat.add_comm]
    have hsplit : ∀ xs : List ℕ, (xs.map (pairDeg (e :: rest))).sum =
        (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum +
        (xs.map (pairDeg rest)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ihx => simp [hstep x, ihx]; omega
    rw [hsplit parents, ih hrest]
    have htwo : (parents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum = 2 := by
      have hcount : ∀ a b, 10 ≤ a → a < b → b < 22 →
          (parents.map fun l => if a = l ∨ b = l then 1 else 0).sum = 2 := by
        intro a b ha hab hb
        have h1 : ∀ l, (if a = l ∨ b = l then 1 else 0) =
            (if a = l then 1 else 0) + (if b = l then 1 else 0) := by
          intro l; split_ifs <;> omega
        have hs : ∀ xs : List ℕ,
            (xs.map fun l => if a = l ∨ b = l then 1 else 0).sum =
            (xs.map fun l => if a = l then 1 else 0).sum +
            (xs.map fun l => if b = l then 1 else 0).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons x xs ihx => simp [h1 x, ihx]; omega
        rw [hs]
        have hsing : ∀ c, 10 ≤ c → c < 22 → (parents.map fun l => if c = l then 1 else 0).sum = 1 := by
          intro c hc1 hc2; interval_cases c <;> decide
        rw [hsing a ha (by omega), hsing b (by omega) hb]
      exact hcount e.1 e.2 he.1 he.2.1 he.2.2
    rw [htwo]; simp [Nat.mul_add]; omega

private theorem sum_image_eq_horiz {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l < 22)
    (himg : ∀ w, G.dist x w = 3 ↔ ∃ l ∈ P, f l = w) :
    ∑ l ∈ P, nbrAt G x (f l) 3 = horiz G x 3 := by
  have : DecidableEq V := Classical.decEq V
  have h1 : P.image f = layer G x 3 := by
    ext w; simp only [mem_image, mem_layer, himg]
  have hinj : Set.InjOn f (P : Set ℕ) := fun a ha b hb hab =>
    hT.inj a (hP a ha) b (hP b hb) hab
  have h2 : ∑ v ∈ P.image f, nbrAt G x v 3 = ∑ l ∈ P, nbrAt G x (f l) 3 :=
    sum_image (f := fun v => nbrAt G x v 3) hinj
  rw [← h2, h1]; rfl

private theorem two_mul_le_horiz_of_tree {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2)) :
    2 * es.length ≤ horiz G x 3 := by
  have : DecidableEq V := Classical.decEq V
  have hvalid3 : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 :=
    fun e he => let h := hvalid e he; ⟨h.1, h.2.1, h.2.2.1⟩
  have hle_pt : ∀ l ∈ parents.toFinset, pairDeg es l ≤ nbrAt G x (f l) 3 := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_parents_iff.mp (List.mem_toFinset.mp hl)
    let flt := es.filter fun e => decide (e.1 = l ∨ e.2 = l)
    let E : Finset V := (flt.map fun e => if e.1 = l then f e.2 else f e.1).toFinset
    have hEcard : #E = flt.length := by
      rw [List.toFinset_card_of_nodup]
      · exact List.length_map ..
      · refine (hnd.filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        rw [List.mem_filter] at he₁ he₂
        have v1 := hvalid3 e₁ he₁.1; have v2 := hvalid3 e₂ he₂.1
        have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
        have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) (hT.inj _ v1.2.2 _ v2.2.2 heq)
        · have hn2 : e₂.1 ≠ l := by omega
          simp only [h1, hn2, ↓reduceIte] at heq
          have := hT.inj _ v1.2.2 _ (by omega) heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          simp only [hn1, h2, ↓reduceIte] at heq
          have := hT.inj _ (by omega) _ v2.2.2 heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          have hn2 : e₂.1 ≠ l := by omega
          simp only [hn1, hn2, ↓reduceIte] at heq
          exact Prod.ext (hT.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
    have hEsub : E ⊆ (layer G x 3).filter (G.Adj (f l)) := by
      intro w hw
      simp only [E, flt, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
      obtain ⟨e, ⟨he, h1 | h1⟩, rfl⟩ := hw
      · have hv := hvalid e he
        simp only [h1, ↓reduceIte, mem_filter, mem_layer]
        exact ⟨(hT.dists_three (by omega) hv.2.2.1).1, h1 ▸ hv.2.2.2⟩
      · have hv := hvalid e he
        have hn : e.1 ≠ l := by omega
        simp only [hn, ↓reduceIte, mem_filter, mem_layer]
        exact ⟨(hT.dists_three hv.1 (by omega)).1, (h1 ▸ hv.2.2.2).symm⟩
    have hdeg_eq : pairDeg es l = flt.length := rfl
    rw [hdeg_eq, ← hEcard]
    exact card_le_card hEsub
  have hsum_h := sum_image_eq_horiz hT parents.toFinset
    (fun l hl => (mem_parents_iff.mp (List.mem_toFinset.mp hl)).2)
    (fun w => ⟨fun hw => by
        obtain ⟨l, hl1, hl2, rfl⟩ := hT.cover₃ hc hw
        exact ⟨l, List.mem_toFinset.mpr (mem_parents_iff.mpr ⟨hl1, hl2⟩), rfl⟩,
      fun ⟨l, hl, heq⟩ => by
        subst heq
        obtain ⟨hl1, hl2⟩ := mem_parents_iff.mp (List.mem_toFinset.mp hl)
        exact (hT.dists_three hl1 hl2).1⟩)
  rw [← sum_pairDeg_eq hvalid3, ← hsum_h]
  exact sum_le_sum hle_pt

private theorem all_horiz_of_eq {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2))
    (heq : 2 * es.length = horiz G x 3) :
    ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ es := by
  intro a b ha hab hb hadj
  by_contra hnm
  have hle := two_mul_le_horiz_of_tree hc hT (es := (a, b) :: es) (List.nodup_cons.mpr ⟨hnm, hnd⟩)
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨ha, hab, hb, hadj⟩
      · exact hvalid e he')
  simp only [List.length_cons] at hle
  omega

/-- The hypotheses of `MixedHubResidualGap` at order `45`, with the negation of `C₄` and `C₈`. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  dh : G.degree h = 4
  dk : G.degree k = 5
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 45

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

theorem ne : h ≠ k := by
  rintro rfl
  have := H.dh; have := H.dk; omega

theorem conn : G.Connected := H.diam.1

theorem excess_eq (w : V) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) =
      (if G.dist w h = 3 then 1 else 0) + (if G.dist w k = 3 then 2 else 0) := by
  classical
  have h1 : ∀ u ∈ layer G w 3, u ≠ h → u ≠ k → G.degree u - 3 = 0 := fun u _ h1 h2 => by
    rw [H.cubic u h1 h2]
  have hsub : (layer G w 3).filter (fun u => u = h ∨ u = k) ⊆ {h, k} := by
    intro u hu; simp only [mem_filter, mem_insert, mem_singleton] at hu ⊢; exact hu.2
  rw [← sum_filter_add_sum_filter_not (layer G w 3) (fun u => u = h ∨ u = k)]
  have hzero : ∑ u ∈ (layer G w 3).filter (fun u => ¬(u = h ∨ u = k)), (G.degree u - 3) = 0 :=
    sum_eq_zero fun u hu => by
      simp only [mem_filter, not_or] at hu
      exact h1 u hu.1 hu.2.1 hu.2.2
  rw [hzero, add_zero]
  have hsum_pair : ∀ (s : Finset V), s ⊆ ({h, k} : Finset V) →
      ∑ u ∈ s, (G.degree u - 3) =
        (if h ∈ s then G.degree h - 3 else 0) + (if k ∈ s then G.degree k - 3 else 0) := by
    intro s hs
    have hsplit : s = (if h ∈ s then {h} else ∅) ∪ (if k ∈ s then {k} else ∅) := by
      ext u
      simp only [mem_union]
      by_cases hh : h ∈ s <;> by_cases hk : k ∈ s <;>
        simp only [hh, hk, ↓reduceIte, mem_singleton, notMem_empty, or_false, false_or]
      · exact ⟨fun hu => by simpa using hs hu, fun hu => by rcases hu with rfl | rfl <;> assumption⟩
      · exact ⟨fun hu => (by simpa using hs hu : u = h ∨ u = k).resolve_right (fun e => hk (e ▸ hu)),
          fun hu => hu ▸ hh⟩
      · exact ⟨fun hu => (by simpa using hs hu : u = h ∨ u = k).resolve_left (fun e => hh (e ▸ hu)),
          fun hu => hu ▸ hk⟩
      · exact ⟨fun hu => (by simpa using hs hu : u = h ∨ u = k).elim (fun e => hh (e ▸ hu))
          (fun e => hk (e ▸ hu)), False.elim⟩
    have hdisj : Disjoint (if h ∈ s then ({h} : Finset V) else ∅)
        (if k ∈ s then ({k} : Finset V) else ∅) := by
      split_ifs <;> simp [H.ne]
    conv_lhs => rw [hsplit]
    rw [sum_union hdisj]
    split_ifs <;> simp
  rw [hsum_pair _ hsub, H.dh, H.dk]
  simp only [mem_filter, mem_layer, true_or, or_true, and_true]

theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 =
      1 + (if G.dist w h = 3 then 1 else 0) + (if G.dist w k = 3 then 2 else 0) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  rw [H.excess_eq w, H.card] at this
  omega

/-- **Two far neighbours at order 45.** Across all four cases `dist h k ∈ {1, 2, 3, 4}`, the
cut leaving `W` is strictly less than `2 |W|`, so some `x ∈ W` has two `W`-neighbours. -/
theorem exists_far_two_nbrs : ∃ x y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
    3 ≤ G.dist h x ∧ 3 ≤ G.dist k x ∧ 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y ∧
    3 ≤ G.dist h z ∧ 3 ≤ G.dist k z := by
  classical
  have hc := H.conn
  let W : Finset V := univ.filter fun w => 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w
  let S : Finset V := (layer G h 2 ∪ layer G k 2).filter fun s => 2 ≤ G.dist h s ∧ 2 ≤ G.dist k s
  have mW : ∀ {w}, w ∈ W ↔ 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w := fun {w} => by simp [W]
  have mS : ∀ {s}, s ∈ S ↔ (G.dist h s = 2 ∨ G.dist k s = 2) ∧ 2 ≤ G.dist h s ∧ 2 ≤ G.dist k s := by
    intro s; simp [S, mem_layer]
  have cut_le_two : ∀ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 := by
    intro s hs
    obtain ⟨h2, dhs, dks⟩ := mS.mp hs
    have hsh : s ≠ h := by rintro rfl; simp at dhs
    have hsk : s ≠ k := by rintro rfl; simp at dks
    obtain ⟨v, hv, hvs⟩ : ∃ v, (v = h ∨ v = k) ∧ G.dist v s = 2 := by
      rcases h2 with h2 | h2
      · exact ⟨h, Or.inl rfl, h2⟩
      · exact ⟨k, Or.inr rfl, h2⟩
    obtain ⟨p, hps, hp⟩ := exists_parent hc v (v := s) (by omega)
    have hsub : W.filter (G.Adj s) ⊆ (G.neighborFinset s).erase p := by
      intro w hw
      rw [mem_filter, mW] at hw
      rw [mem_erase, mem_neighborFinset]
      refine ⟨?_, hw.2⟩
      rintro rfl
      rcases hv with rfl | rfl <;> omega
    have c := card_le_card hsub
    rw [card_erase_of_mem ((mem_neighborFinset ..).mpr hps.symm),
      card_neighborFinset_eq_degree, H.cubic s hsh hsk] at c
    exact c
  by_contra hno
  have hcut_lo : #W * 2 ≤ ∑ s ∈ S, #(W.filter (G.Adj s)) := by
    have inn : ∀ w ∈ W, 2 ≤ #(S.filter (G.Adj w)) := by
      intro w hw
      rw [mW] at hw
      have hwd : G.degree w = 3 :=
        H.cubic w (by rintro rfl; simp at hw) (by rintro rfl; simp at hw)
      have one : #(W.filter (G.Adj w)) ≤ 1 := by
        by_contra h2
        obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < #(W.filter (G.Adj w)))
        rw [mem_filter, mW] at hy hz
        exact hno ⟨w, y, z, hyz, hy.2, hz.2, hw.1, hw.2, hy.1.1, hy.1.2, hz.1.1, hz.1.2⟩
      have hsub : G.neighborFinset w ⊆ W.filter (G.Adj w) ∪ S.filter (G.Adj w) := by
        intro v hv
        rw [mem_neighborFinset] at hv
        have t1 := dist_adj_le hc h hv
        have t2 := dist_adj_le hc k hv
        by_cases hf : 3 ≤ G.dist h v ∧ 3 ≤ G.dist k v
        · exact mem_union_left _ (mem_filter.mpr ⟨mW.mpr hf, hv⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨mS.mpr ?_, hv⟩)
          omega
      have c := card_le_card hsub
      rw [card_neighborFinset_eq_degree, hwd] at c
      have := card_union_le (W.filter (G.Adj w)) (S.filter (G.Adj w))
      omega
    have e := sum_card_filter_adj_comm (G := G) W S
    have lo : #W * 2 ≤ ∑ w ∈ W, #(S.filter (G.Adj w)) := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum inn
    omega
  have hcover : 45 ≤ #W + #(ball G h 2 ∪ ball G k 2) := by
    have hsub : (univ : Finset V) ⊆ W ∪ (ball G h 2 ∪ ball G k 2) := by
      intro w _; rw [mem_union, mem_union, mem_ball, mem_ball, mW]; omega
    have c := card_le_card hsub
    rw [card_univ, H.card] at c
    have := card_union_le W (ball G h 2 ∪ ball G k 2)
    omega
  have hd_pos : 1 ≤ G.dist h k := by
    by_contra h0
    exact H.ne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp (by omega)).resolve_right
      (fun hn => hn (hc h k)))
  have hd_le : G.dist h k ≤ 4 := H.diam.2 h k
  by_cases hadj : G.dist h k = 1
  · -- Case 1: `h` and `k` adjacent. `#B ≤ 23`, `#S ≤ 14`, `cut ≤ 28 < 44`.
    have hhk : G.Adj h k := SimpleGraph.dist_eq_one_iff_adj.mp hadj
    let B1 : Finset V := ball G h 1 ∪ ball G k 1
    let R1 : Finset V := (G.neighborFinset h).erase k ∪ (G.neighborFinset k).erase h
    have hB1 : B1 ⊆ {h, k} ∪ R1 := by
      intro u hu
      simp only [B1, R1, mem_union, mem_ball, mem_insert, mem_singleton, mem_erase,
        mem_neighborFinset] at hu ⊢
      rcases hu with h1 | h1
      · by_cases euh : u = h
        · exact Or.inl (Or.inl euh)
        · have du1 : G.dist h u = 1 := by
            have : G.dist h u ≠ 0 := fun e => euh ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right (fun hn => hn (hc h u))).symm
            omega
          by_cases euk : u = k
          · exact Or.inl (Or.inr euk)
          · exact Or.inr (Or.inl ⟨euk, SimpleGraph.dist_eq_one_iff_adj.mp du1⟩)
      · by_cases euk : u = k
        · exact Or.inl (Or.inr euk)
        · have du1 : G.dist k u = 1 := by
            have : G.dist k u ≠ 0 := fun e => euk ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right (fun hn => hn (hc k u))).symm
            omega
          by_cases euh : u = h
          · exact Or.inl (Or.inl euh)
          · exact Or.inr (Or.inr ⟨euh, SimpleGraph.dist_eq_one_iff_adj.mp du1⟩)
    have hR1_card : #R1 ≤ 7 := by
      have u := card_union_le ((G.neighborFinset h).erase k) ((G.neighborFinset k).erase h)
      rw [card_erase_of_mem ((mem_neighborFinset ..).mpr hhk),
        card_erase_of_mem ((mem_neighborFinset ..).mpr hhk.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, H.dh, H.dk] at u
      omega
    have hB1_card : #B1 ≤ 9 := by
      have c := card_le_card hB1
      have u := card_union_le ({h, k} : Finset V) R1
      have p := card_pair H.ne
      omega
    have hS_sub : S ⊆ R1.biUnion fun u => (G.neighborFinset u).filter fun s => s ≠ h ∧ s ≠ k := by
      intro s hs
      obtain ⟨h2, dhs, dks⟩ := mS.mp hs
      have hsh : s ≠ h := by rintro rfl; simp at dhs
      have hsk : s ≠ k := by rintro rfl; simp at dks
      obtain ⟨v, hv, hvs⟩ : ∃ v, (v = h ∨ v = k) ∧ G.dist v s = 2 := by
        rcases h2 with h2 | h2; exact ⟨h, Or.inl rfl, h2⟩; exact ⟨k, Or.inr rfl, h2⟩
      obtain ⟨u, hus, hu⟩ := exists_parent hc v (v := s) (by omega)
      have hvu : G.Adj v u := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have huR : u ∈ R1 := by
        simp only [R1, mem_union, mem_erase, mem_neighborFinset]
        rcases hv with rfl | rfl
        · left
          refine ⟨?_, hvu⟩
          rintro rfl; have := SimpleGraph.dist_eq_one_iff_adj.mpr hus; omega
        · right
          refine ⟨?_, hvu⟩
          rintro rfl; have := SimpleGraph.dist_eq_one_iff_adj.mpr hus; omega
      exact mem_biUnion.mpr ⟨u, huR, mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hus, hsh, hsk⟩⟩
    have hS_card : #S ≤ 14 := by
      calc #S ≤ #(R1.biUnion fun u => (G.neighborFinset u).filter fun s => s ≠ h ∧ s ≠ k) :=
              card_le_card hS_sub
        _ ≤ ∑ u ∈ R1, #((G.neighborFinset u).filter fun s => s ≠ h ∧ s ≠ k) := card_biUnion_le
        _ ≤ ∑ _u ∈ R1, 2 := by
              refine sum_le_sum fun u hu => ?_
              simp only [R1, mem_union, mem_erase, mem_neighborFinset] at hu
              obtain ⟨v, hvu, hvhk⟩ : ∃ v, G.Adj u v ∧ (v = h ∨ v = k) := by
                rcases hu with ⟨-, ha⟩ | ⟨-, ha⟩
                · exact ⟨h, ha.symm, Or.inl rfl⟩
                · exact ⟨k, ha.symm, Or.inr rfl⟩
              have huh : u ≠ h := by rcases hu with ⟨-, ha⟩ | ⟨h1, -⟩; exact ha.ne.symm; exact h1
              have huk : u ≠ k := by rcases hu with ⟨h1, -⟩ | ⟨-, ha⟩; exact h1; exact ha.ne.symm
              have hsub2 : (G.neighborFinset u).filter (fun s => s ≠ h ∧ s ≠ k) ⊆
                  (G.neighborFinset u).erase v := by
                intro s hs; rw [mem_filter] at hs; rw [mem_erase]
                exact ⟨by rintro rfl; rcases hvhk with rfl | rfl; exact hs.2.1 rfl; exact hs.2.2 rfl, hs.1⟩
              have c := card_le_card hsub2
              rw [card_erase_of_mem ((mem_neighborFinset ..).mpr hvu),
                card_neighborFinset_eq_degree, H.cubic u huh huk] at c
              exact c
        _ = #R1 * 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ 14 := by omega
    have hB_sub : ball G h 2 ∪ ball G k 2 ⊆ B1 ∪ S := by
      intro u hu
      simp only [B1, mem_union, mem_ball, mS] at hu ⊢
      omega
    have hB_card : #(ball G h 2 ∪ ball G k 2) ≤ 23 := by
      have := card_le_card hB_sub
      have := card_union_le B1 S
      omega
    have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum cut_le_two
    omega
  · -- Nonadjacent cases: `G.dist h k ∈ {2, 3, 4}`.
    have nadj : ¬G.Adj h k := fun ha => hadj (SimpleGraph.dist_eq_one_iff_adj.mpr ha)
    have sphh : #(layer G h 2) ≤ 8 := by
      have h2 := card_layer_succ_le hc h (i := 1) le_rfl
      rw [layer_one] at h2
      have e : ∑ u ∈ G.neighborFinset h, (G.degree u - 1) = ∑ _u ∈ G.neighborFinset h, 2 :=
        sum_congr rfl fun u hu => by
          rw [mem_neighborFinset] at hu
          rw [H.cubic u hu.ne.symm fun e => nadj (e ▸ hu)]
      rw [e, sum_const, card_neighborFinset_eq_degree, H.dh, smul_eq_mul] at h2
      exact h2
    have sphk : #(layer G k 2) ≤ 10 := by
      have h2 := card_layer_succ_le hc k (i := 1) le_rfl
      rw [layer_one] at h2
      have e : ∑ u ∈ G.neighborFinset k, (G.degree u - 1) = ∑ _u ∈ G.neighborFinset k, 2 :=
        sum_congr rfl fun u hu => by
          rw [mem_neighborFinset] at hu
          rw [H.cubic u (fun e => nadj (e ▸ hu).symm) hu.ne.symm]
      rw [e, sum_const, card_neighborFinset_eq_degree, H.dk, smul_eq_mul] at h2
      exact h2
    have blh : #(ball G h 2) ≤ 13 := by
      have hb := card_le_card (ball_two_subset (G := G) h)
      have u1 := card_union_le (layer G h 0 ∪ layer G h 1) (layer G h 2)
      have u2 := card_union_le (layer G h 0) (layer G h 1)
      have l0 : #(layer G h 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G h 1) = 4 := by rw [layer_one, card_neighborFinset_eq_degree, H.dh]
      omega
    have blk : #(ball G k 2) ≤ 16 := by
      have hb := card_le_card (ball_two_subset (G := G) k)
      have u1 := card_union_le (layer G k 0 ∪ layer G k 1) (layer G k 2)
      have u2 := card_union_le (layer G k 0) (layer G k 1)
      have l0 : #(layer G k 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G k 1) = 5 := by rw [layer_one, card_neighborFinset_eq_degree, H.dk]
      omega
    have uB := card_union_add_card_inter (ball G h 2) (ball G k 2)
    by_cases hd2 : G.dist h k = 2
    · -- Case 2: `dist h k = 2`, 3 vertices `{h, m, k}` in intersection (`#W ≥ 19`, `cut ≤ 36 < 38`).
      obtain ⟨m, hmk, hm⟩ := exists_parent hc h (v := k) (by omega)
      have hmh : m ≠ h := by rintro rfl; simp at hm; omega
      have hmk' : m ≠ k := hmk.ne
      have hsubI : ({h, m, k} : Finset V) ⊆ ball G h 2 ∩ ball G k 2 := by
        intro u hu
        simp only [mem_insert, mem_singleton, mem_inter, mem_ball] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · exact ⟨by simp, by rw [SimpleGraph.dist_comm]; omega⟩
        · exact ⟨by omega, by rw [SimpleGraph.dist_comm, SimpleGraph.dist_eq_one_iff_adj.mpr hmk]; omega⟩
        · exact ⟨by omega, by simp⟩
      have hI : 3 ≤ #(ball G h 2 ∩ ball G k 2) := by
        have c := card_le_card hsubI
        rw [card_insert_of_notMem (by simp [hmh.symm, H.ne]), card_pair hmk'] at c
        exact c
      have hS_le : #S ≤ 18 := by
        have h1 : #S ≤ #(layer G h 2 ∪ layer G k 2) :=
          card_le_card (filter_subset (fun s => 2 ≤ G.dist h s ∧ 2 ≤ G.dist k s) (layer G h 2 ∪ layer G k 2))
        have := card_union_le (layer G h 2) (layer G k 2)
        omega
      have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
        rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum cut_le_two
      omega
    by_cases hd3 : G.dist h k = 3
    · -- Case 3: `dist h k = 3`, geodesic `h - u - v - k`, `u, v ∈ ball_inter` (`#W ≥ 18`)
      -- and `u ∉ S, v ∉ S` (`#S ≤ 16`, `cut ≤ 32 < 36`).
      obtain ⟨v, hvk, hv⟩ := exists_parent hc h (v := k) (by omega)
      obtain ⟨u, huv, hu⟩ := exists_parent hc h (v := v) (by omega)
      have hku : G.dist k u = 2 := by
        have t := dist_le_dist_add hc k v u
        have t2 := dist_le_dist_add hc h u k
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvk.symm,
          SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm] at t
        rw [SimpleGraph.dist_comm (u := u)] at t2
        omega
      have hkv : G.dist k v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvk.symm
      have huv_ne : u ≠ v := huv.ne
      have hsubI : ({u, v} : Finset V) ⊆ ball G h 2 ∩ ball G k 2 := by
        intro z hz; simp only [mem_insert, mem_singleton, mem_inter, mem_ball] at hz ⊢
        rcases hz with rfl | rfl <;> omega
      have hI : 2 ≤ #(ball G h 2 ∩ ball G k 2) := by
        have c := card_le_card hsubI; rw [card_pair huv_ne] at c; exact c
      have hS_sub : S ⊆ (layer G h 2).erase v ∪ (layer G k 2).erase u := by
        intro s hs
        obtain ⟨h2, dhs, dks⟩ := mS.mp hs
        simp only [mem_union, mem_erase, mem_layer]
        rcases h2 with h2 | h2
        · left; exact ⟨by rintro rfl; omega, h2⟩
        · right; exact ⟨by rintro rfl; omega, h2⟩
      have hS_le : #S ≤ 16 := by
        have c := card_le_card hS_sub
        have u1 := card_union_le ((layer G h 2).erase v) ((layer G k 2).erase u)
        rw [card_erase_of_mem (mem_layer.mpr (by omega)),
          card_erase_of_mem (mem_layer.mpr hku)] at u1
        omega
      have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
        rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum cut_le_two
      omega
    · -- Case 4: `dist h k = 4`, geodesic `h - u - m - v - k`, `m ∈ ball_inter` (`#W ≥ 17`),
      -- `m ∈ layer h 2 ∩ layer k 2` has at most 1 W-neighbour (`cut ≤ 1 + 2*16 = 33 < 34`).
      have hd4 : G.dist h k = 4 := by omega
      obtain ⟨v, hvk, hv⟩ := exists_parent hc h (v := k) (by omega)
      obtain ⟨m, hmv, hm⟩ := exists_parent hc h (v := v) (by omega)
      obtain ⟨u, hum, hu⟩ := exists_parent hc h (v := m) (by omega)
      have hkm : G.dist k m = 2 := by
        have t1 := dist_le_dist_add hc k v m
        have t2 := dist_le_dist_add hc h m k
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvk.symm,
          SimpleGraph.dist_eq_one_iff_adj.mpr hmv.symm] at t1
        rw [SimpleGraph.dist_comm (u := m)] at t2
        omega
      have hI : 1 ≤ #(ball G h 2 ∩ ball G k 2) :=
        Finset.card_pos.mpr ⟨m, mem_inter.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr (by omega)⟩⟩
      have hmS : m ∈ S := mS.mpr ⟨Or.inl (by omega), by omega, by omega⟩
      have huv_ne : u ≠ v := by rintro rfl; omega
      have hmh : m ≠ h := by rintro rfl; simp at hm; omega
      have hmk : m ≠ k := by rintro rfl; simp at hkm
      have hcut_m : #(W.filter (G.Adj m)) ≤ 1 := by
        have hsub : W.filter (G.Adj m) ⊆ ((G.neighborFinset m).erase u).erase v := by
          intro w hw
          rw [mem_filter, mW] at hw
          simp only [mem_erase, mem_neighborFinset]
          refine ⟨?_, ?_, hw.2⟩
          · rintro rfl; have := SimpleGraph.dist_eq_one_iff_adj.mpr hvk.symm; omega
          · rintro rfl; omega
        have c := card_le_card hsub
        have hv_mem : v ∈ (G.neighborFinset m).erase u :=
          mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset ..).mpr hmv⟩
        rw [card_erase_of_mem hv_mem, card_erase_of_mem ((mem_neighborFinset ..).mpr hum.symm),
          card_neighborFinset_eq_degree, H.cubic m hmh hmk] at c
        exact c
      have hS_er : #(S.erase m) ≤ 16 := by
        have hsub : S.erase m ⊆ (layer G h 2).erase m ∪ (layer G k 2).erase m := by
          intro s hs
          rw [mem_erase, mS] at hs
          simp only [mem_union, mem_erase, mem_layer]
          rcases hs.2.1 with h2 | h2
          · exact Or.inl ⟨hs.1, h2⟩
          · exact Or.inr ⟨hs.1, h2⟩
        have c := card_le_card hsub
        have u1 := card_union_le ((layer G h 2).erase m) ((layer G k 2).erase m)
        rw [card_erase_of_mem (mem_layer.mpr (by omega)),
          card_erase_of_mem (mem_layer.mpr hkm)] at u1
        omega
      have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ 33 := by
        rw [← add_sum_erase _ _ hmS]
        have hrest : ∑ s ∈ S.erase m, #(W.filter (G.Adj s)) ≤ #(S.erase m) * 2 := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun s hs => cut_le_two s (mem_of_mem_erase hs)
        omega
      omega

/-- **Refuting a chart using `init 45 E cl 0 0`.** -/
theorem false_of_chart_labels_init0 (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 45 ∧ e.2 < 45) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 45, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 45) (hq : q < 45)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 45 [(p, 4), (q, 5)] (Completion.init 45 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 45 → j < 45 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hpq : p ≠ q := fun e => H.ne (hgp.symm.trans ((congrArg g e).trans hgq))
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 45) (by omega : 0 < 45) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two_gen p q 4 5 i hpq]
  split_ifs with h1 h2
  · rw [h1, hgp, H.dh]
  · rw [h2, hgq, H.dk]
  · exact H.cubic _ (fun e => h1 (inj hi hp (e.trans hgp.symm)))
      (fun e => h2 (inj hi hq (e.trans hgq.symm)))

omit H in
/-- Helper: in a rooted tree, a vertex `w` at distance 4 from `x` and distance 3 from `f b`
(`b ∈ {1, 2, 3}`) has a layer-three parent `f l` with `anc l = b`. -/
private theorem exists_parent_in_branch {x w : V} {f : ℕ → V} (hc : G.Connected)
    (hT : IsTree G x f) {b : ℕ} (hb : 0 < b) (hb' : b < 4)
    (dw : G.dist x w = 4) (dbw : G.dist (f b) w = 3) :
    ∃ l, 10 ≤ l ∧ l < 22 ∧ anc l = b ∧ G.Adj (f l) w := by
  have db : G.dist x (f b) = 1 := by rw [hT.dist b (by omega)]; interval_cases b <;> decide
  obtain ⟨p, q, hbp, hpq, hqw, dp, dq⟩ := dist_three_step_layer4 hc db dw dbw
  obtain ⟨l, hl, hl', rfl⟩ := hT.cover₃ hc dq
  have hpl : p = f (par l) := hT.up l hl hl' p hpq.symm dp
  have hp4 : 4 ≤ par l := (anc_of_three l hl' hl).2.2.2.1
  have hp10 : par l < 10 := par_lt_ten l hl'
  have hbp' : G.Adj (f (par l)) (f b) := by rw [← hpl]; exact hbp.symm
  obtain ⟨j, hj, hmj, heqb⟩ := hT.nbr (par l) hp10 (f b) hbp'
  have hjb : j = b := hT.inj j hj b (by omega) heqb.symm
  rw [hjb] at hmj
  have hpar2 : b = par (par l) := by
    rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · have := lay_par b (by omega) hb; rw [h] at this
      have := lay_two_three (par l) (by omega) hp4
      have : chartLayer b = 1 := by interval_cases b <;> decide
      omega
  rw [par_par_eq_anc l hl' hl] at hpar2
  exact ⟨l, hl, hl', hpar2.symm, hqw⟩

/-- Two distinct branches cannot both see the same rim vertex `w` at distance three (`C₈`). -/
private theorem branch_unique_of_rim {x w : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₁' : b₁ < 4) (hb₂ : 0 < b₂) (hb₂' : b₂ < 4)
    (dw : G.dist x w = 4) (d₁ : G.dist (f b₁) w = 3) (d₂ : G.dist (f b₂) w = 3) :
    b₁ = b₂ := by
  obtain ⟨l₁, hl₁, hl₁', ha₁, al₁⟩ := exists_parent_in_branch hc hT hb₁ hb₁' dw d₁
  obtain ⟨l₂, hl₂, hl₂', ha₂, al₂⟩ := exists_parent_in_branch hc hT hb₂ hb₂' dw d₂
  by_cases he : l₁ = l₂
  · rw [← ha₁, ← ha₂, he]
  · obtain ⟨hanc, -⟩ := fold_parents_of_tree hT H.no4 H.no8 dw hl₁ hl₁' hl₂ hl₂' he al₁.symm al₂.symm
    rw [← ha₁, ← ha₂, hanc]

/-- Two distinct branches cannot both connect via horizontal edges to the same layer-three vertex
`f c` (`C₈`). -/
private theorem false_of_two_branch_horiz_same {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {u₁ u₂ c : ℕ} (hu₁ : 10 ≤ u₁) (hu₁' : u₁ < 22) (hu₂ : 10 ≤ u₂) (hu₂' : u₂ < 22)
    (hc10 : 10 ≤ c) (hc' : c < 22) (ha1 : anc u₁ = 1) (ha2 : anc u₂ = 2) (hac : anc c = 3)
    (a₁ : G.Adj (f u₁) (f c)) (a₂ : G.Adj (f u₂) (f c)) : False := by
  obtain ⟨xa1, aa1, ap1⟩ := hT.path_three hu₁ hu₁'
  obtain ⟨xa2, aa2, ap2⟩ := hT.path_three hu₂ hu₂'
  obtain ⟨du1, dp1, da1⟩ := hT.dists_three hu₁ hu₁'
  obtain ⟨du2, dp2, da2⟩ := hT.dists_three hu₂ hu₂'
  have dc : G.dist x (f c) = 3 := (hT.dists_three hc10 hc').1
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have hp1_lt : par u₁ < 22 := par_lt u₁ hu₁'
  have hp2_lt : par u₂ < 22 := par_lt u₂ hu₂'
  have ha1_lt : anc u₁ < 22 := by omega
  have ha2_lt : anc u₂ < 22 := by omega
  have n_a : f (anc u₁) ≠ f (anc u₂) := fun e => by have := hT.inj _ ha1_lt _ ha2_lt e; omega
  have n_p : f (par u₁) ≠ f (par u₂) := fun e => by
    have := hT.inj _ hp1_lt _ hp2_lt e
    have h1 := par_par_eq_anc u₁ hu₁' hu₁
    have h2 := par_par_eq_anc u₂ hu₂' hu₂
    rw [this] at h1; omega
  have n_u : f u₁ ≠ f u₂ := fun e => by have := hT.inj _ hu₁' _ hu₂' e; subst this; omega
  have n_1c : f u₁ ≠ f c := fun e => by have := hT.inj _ hu₁' _ hc' e; subst this; omega
  have n_2c : f u₂ ≠ f c := fun e => by have := hT.inj _ hu₂' _ hc' e; subst this; omega
  exact H.no8 (hasCycleOfLength_eight xa1 aa1 ap1 a₁ a₂.symm ap2.symm aa2.symm xa2.symm
    (by nodup_by neq_at (G.dist x)))

/-- **Case 1: some W-root has `t = 0`.** -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  have hc := H.conn
  have hxh' : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hxk' : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hid := H.identity hxh' hxk'
  simp only [hxh, hxk, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hid
  obtain ⟨mh3, hmh3⟩ := even_horiz (G := G) x 3
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have b4 : surplus G x 4 = 1 := by omega
  have cub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (cub (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub h1 h2 b2 b3 ha hb hc' hab hac hbc
  obtain ⟨r, dr, hr2, hruniq⟩ := surplus_one_unique hc (rfl : 4 = 3 + 1) b4
  obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt (by omega : 2 ≤ nbrAt G x r 3)
  obtain ⟨u₀, hu₀, hu₀', rfl⟩ := hT₀.cover₃ hc dp₁
  obtain ⟨v₀, hv₀, hv₀', rfl⟩ := hT₀.cover₃ hc dp₂
  have huv₀ : u₀ ≠ v₀ := fun e => hp12 (congrArg f₀ e)
  obtain ⟨hanc, hpar⟩ := fold_parents_of_tree hT₀ H.no4 H.no8 dr hu₀ hu₀' hv₀ hv₀' huv₀ a₁ a₂
  obtain ⟨u, v, hu, huv, hv, han, hpr, au, av⟩ :
      ∃ u v, 10 ≤ u ∧ u < v ∧ v < 22 ∧ anc u = anc v ∧ par u ≠ par v ∧
        G.Adj r (f₀ u) ∧ G.Adj r (f₀ v) := by
    rcases lt_or_gt_of_ne huv₀ with hlt | hgt
    · exact ⟨u₀, v₀, hu₀, hlt, hv₀', hanc, hpar, a₁, a₂⟩
    · exact ⟨v₀, u₀, hv₀, hgt, hu₀', hanc.symm, hpar.symm, a₂, a₁⟩
  have hnf := normFoldCode_ok u (mem_parents_iff.mpr ⟨hu, by omega⟩)
    v (mem_parents_iff.mpr ⟨by omega, hv⟩) huv han hpr
  generalize normFoldCode u v = code at hnf
  let f := f₀ ∘ fullAut code
  have hT : IsTree G x f := hT₀.comp (isAut_fullAut code)
  have ar18 : G.Adj r (f 18) := by
    rcases hnf with ⟨e1, -⟩ | ⟨e1, -⟩
    · change G.Adj r (f₀ (fullAut code 18)); rw [e1]; exact au
    · change G.Adj r (f₀ (fullAut code 18)); rw [e1]; exact av
  have ar20 : G.Adj r (f 20) := by
    rcases hnf with ⟨-, e2⟩ | ⟨-, e2⟩
    · change G.Adj r (f₀ (fullAut code 20)); rw [e2]; exact av
    · change G.Adj r (f₀ (fullAut code 20)); rw [e2]; exact au
  -- `f 3 ∈ W` has `b₃ ≥ 1` (from the fold `r`), forcing `t(f 3) = 3`, so both hubs are in branch C.
  have af3 : G.Adj x (f 3) := by
    have h := hT.adj 3 (by decide) (by decide); change G.Adj (f 0) (f 3) at h; rwa [hT.root] at h
  have df3h : 3 ≤ G.dist h (f 3) := by
    have := dist_le_dist_add hc x (f 3) h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr af3, SimpleGraph.dist_comm (u := f 3)] at this; omega
  have df3k : 3 ≤ G.dist k (f 3) := by
    have := dist_le_dist_add hc x (f 3) k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr af3, SimpleGraph.dist_comm (u := f 3)] at this; omega
  have hb3_f3 : 1 ≤ surplus G (f 3) 3 := by
    obtain ⟨y, hy, hyr, d18, d20⟩ := fold hc b2 H.no8 dr
      (hT.dists_three (by decide) (by decide)).1 (hT.dists_three (by decide) (by decide)).1
      (fun e => by have := hT.inj 18 (by decide) 20 (by decide) e; omega) ar18.symm ar20.symm
    have hy3 : y = f 3 := by
      have d18' : G.dist (f (anc 18)) (f 18) = 2 := hT.dist_anc hc (by decide) (by decide)
      have ha18 : anc 18 = 3 := by decide
      rw [ha18] at d18'
      have d3x : G.dist x (f 3) = 1 := by rw [hT.dist 3 (by decide)]; decide
      have dyx : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy
      exact eq_of_dist_le_two hc b2 b3 dyx d3x (hT.dists_three (l := 18) (by decide) (by decide)).1
        (by omega) (by omega)
    subst hy3
    have h2' := two_le_nbrAt d18 d20 ar18 ar20
      (fun e => by have := hT.inj 18 (by decide) 20 (by decide) e; omega)
    have := sub_one_le_surplus (G := G) (y := f 3) (i := 2) (j := 3) rfl hyr
    omega
  have hid3 := H.identity df3h df3k
  have hf3h : G.dist (f 3) h = 3 := by split_ifs at hid3 <;> omega
  have hf3k : G.dist (f 3) k = 3 := by split_ifs at hid3 <;> omega
  obtain ⟨-, g, -, hErange, hE, hCl, hfar, hRim⟩ :=
    TreeChart.exists_labels hc hT (n := 45) (near := []) (hor := []) (rlist := [(r, (18, 20))])
      (fun l hl hl' => by
        simp only [excessOf, List.filter_nil, List.map_nil, List.sum_nil, add_zero]
        exact H.cubic _ (by rintro rfl; have := (hT.dists_three hl hl').1; omega)
          (by rintro rfl; have := (hT.dists_three hl hl').1; omega))
      List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
      (fun a b ha hab hb hadj => absurd hadj
        (not_adj_of_horiz_eq_zero h3 (hT.dists_three ha (by omega)).1 (hT.dists_three (by omega) hb).1))
      (by simp)
      (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; dsimp only
          exact ⟨dr, by decide, by decide, by decide, rfl, ar18, ar20⟩)
      (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr')
      (fun r' dr' hn2 => by
        by_contra hne
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hne
        have := hruniq r' dr' hne; omega)
      (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; decide)
  obtain ⟨ph, hph1, hph2, hgph, hbrh⟩ := hRim h hxh
  obtain ⟨pk, hpk1, hpk2, hgpk, hbrk⟩ := hRim k hxk
  obtain ⟨lh, hlh1, hlh2, hanch, hhq⟩ :=
    exists_parent_in_branch hc hT (b := 3) (by decide) (by decide) hxh hf3h
  obtain ⟨lk, hlk1, hlk2, hanck, hkq⟩ :=
    exists_parent_in_branch hc hT (b := 3) (by decide) (by decide) hxk hf3k
  have hph_mem : ph ∈ branchRim 45 [] [] [(18, 20)] 3 := by
    simp only [branchRim, allRim, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨ph - 22, by omega, by omega⟩, (hbrh lh hlh1 hlh2 hhq).trans hanch⟩
  have hpk_mem : pk ∈ branchRim 45 [] [] [(18, 20)] 3 := by
    simp only [branchRim, allRim, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨pk - 22, by omega, by omega⟩, (hbrk lk hlk1 hlk2 hkq).trans hanck⟩
  exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
    (Certs.refuted_t0 ph pk hph_mem hpk_mem)

/-- **Case 2: every W-root sees at least one hub at distance three.** -/
theorem false_of_not0 (ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
    G.dist w h = 3 ∨ G.dist w k = 3) : False := by
  have : DecidableEq V := Classical.decEq V
  have hc := H.conn
  obtain ⟨x, y, z, hyz, hxy, hxz, hxh, hxk, hyh, hyk, hzh, hzk⟩ := H.exists_far_two_nbrs
  have hxh' : 3 ≤ G.dist x h := by rw [SimpleGraph.dist_comm]; exact hxh
  have hxk' : 3 ≤ G.dist x k := by rw [SimpleGraph.dist_comm]; exact hxk
  have hid := H.identity hxh hxk
  have hid_le : 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 + 10 * surplus G x 2 +
      4 * surplus G x 3 + surplus G x 4 ≤ 4 := by split_ifs at hid <;> omega
  obtain ⟨mh2, hmh2⟩ := even_horiz (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have hdx : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  -- First rule out `b₃ = 1`: it forces `t(x) = 3` and `h₃ = 0`, contradicting `t(y) ≥ 1`.
  have b3 : surplus G x 3 = 0 := by
    by_contra hb3
    have ht3 : G.dist x h = 3 ∧ G.dist x k = 3 := by split_ifs at hid <;> omega
    have h3z : horiz G x 3 = 0 := by split_ifs at hid <;> omega
    rcases ht y hyh hyk with eyh | eyk
    · obtain ⟨p, q, -, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1 hdx ht3.1 eyh
      rcases dq with dq2 | dq3
      · exact not_adj_of_horiz_eq_zero h2 dp dq2 hpq
      · exact not_adj_of_horiz_eq_zero h3z dq3 ht3.1 hqh
    · obtain ⟨p, q, -, hpq, hqk, dp, dq⟩ := dist_three_step_layer3 hc h1 hdx ht3.2 eyk
      rcases dq with dq2 | dq3
      · exact not_adj_of_horiz_eq_zero h2 dp dq2 hpq
      · exact not_adj_of_horiz_eq_zero h3z dq3 ht3.2 hqk
  -- Pick the third neighbour `c` of `x` and build `IsTree G x f₀` with `f₀ 1 = y, f₀ 2 = z`.
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨c, hxc, hcy, hcz⟩ : ∃ c, G.Adj x c ∧ c ≠ y ∧ c ≠ z := by
    have hdegx : #(G.neighborFinset x) = 3 := by
      rw [card_neighborFinset_eq_degree, cub2 (by rw [SimpleGraph.dist_self]; omega)]
    have hsub : ({y, z} : Finset V) ⊂ G.neighborFinset x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => by have := congrArg Finset.card heq; rw [card_pair hyz, hdegx] at this; omega⟩
      simp only [mem_insert, mem_singleton, mem_neighborFinset] at hw ⊢
      rcases hw with rfl | rfl; exact hxy; exact hxz
    obtain ⟨c, hcN, hcnyz⟩ := Finset.exists_of_ssubset hsub
    simp only [mem_insert, mem_singleton, not_or] at hcnyz
    exact ⟨c, (mem_neighborFinset ..).mp hcN, hcnyz.1, hcnyz.2⟩
  obtain ⟨f₀, hT₀, hf1, hf2, -⟩ := exists_isTree hc cub2 h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm hcz.symm
  -- Helper: a hub at distance 3 from `x` must lie in branch 3 (`18..21`) since `y, z ∈ W`.
  have hub_in_C : ∀ {u : V}, 3 ≤ G.dist u (f₀ 1) → 3 ≤ G.dist u (f₀ 2) → G.dist x u = 3 →
      ∃ l ∈ [18, 19, 20, 21], f₀ l = u := by
    intro u d1 d2 dxu
    obtain ⟨l, hl, hl', rfl⟩ := hT₀.cover₃ hc dxu
    have hanc : anc l = 3 := by
      have ha1 : anc l ≠ 1 := fun e => by
        have := hT₀.dist_anc hc hl hl'; rw [e, SimpleGraph.dist_comm] at this; omega
      have ha2 : anc l ≠ 2 := fun e => by
        have := hT₀.dist_anc hc hl hl'; rw [e, SimpleGraph.dist_comm] at this; omega
      have := (anc_of_three l hl' hl).1; have := (anc_of_three l hl' hl).2.1; omega
    have h18 : 18 ≤ l := by unfold anc at hanc; split_ifs at hanc <;> omega
    exact ⟨l, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, rfl⟩
  have hyh' : 3 ≤ G.dist h (f₀ 1) := hf1 ▸ hyh
  have hyk' : 3 ≤ G.dist k (f₀ 1) := hf1 ▸ hyk
  have hzh' : 3 ≤ G.dist h (f₀ 2) := hf2 ▸ hzh
  have hzk' : 3 ≤ G.dist k (f₀ 2) := hf2 ▸ hzk
  have hty : G.dist (f₀ 1) h = 3 ∨ G.dist (f₀ 1) k = 3 := hf1 ▸ ht y hyh hyk
  have htz : G.dist (f₀ 2) h = 3 ∨ G.dist (f₀ 2) k = 3 := hf2 ▸ ht z hzh hzk
  by_cases hxh3 : G.dist x h = 3
  · by_cases hxk3 : G.dist x k = 3
    · -- **Subcase 2c (`t = 3`): both `h` and `k` at depth 3 in branch `C` (`h₃ + b₄ = 4`).**
      have hid3 : horiz G x 3 + surplus G x 4 = 4 := by
        simp only [h1, h2, b2, b3, hxh3, hxk3, ↓reduceIte] at hid; omega
      obtain ⟨lh, hlh, hflh⟩ := hub_in_C hyh' hzh' hxh3
      obtain ⟨lk, hlk, hflk⟩ := hub_in_C hyk' hzk' hxk3
      have hlh_b : 18 ≤ lh ∧ lh < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh; omega
      have hlk_b : 18 ≤ lk ∧ lk < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlk; omega
      -- Both `f₀ 1` and `f₀ 2` must see distinct hubs via horizontal edges.
      have hnot_both : ∀ (l : ℕ), 18 ≤ l → l < 22 →
          G.dist (f₀ 1) (f₀ l) = 3 → G.dist (f₀ 2) (f₀ l) = 3 → False := fun l hl1 hl2 d1 d2 => by
        obtain ⟨u₁, hu₁, hu₁', ha₁, a₁⟩ :=
          exists_horiz_of_dist_three hc hT₀ h1 h2 (by decide) (by decide) (by omega) hl2 d1
        obtain ⟨u₂, hu₂, hu₂', ha₂, a₂⟩ :=
          exists_horiz_of_dist_three hc hT₀ h1 h2 (by decide) (by decide) (by omega) hl2 d2
        have hac : anc l = 3 := by unfold anc; split_ifs <;> omega
        exact H.false_of_two_branch_horiz_same hT₀ hu₁ hu₁' hu₂ hu₂' (by omega) hl2 ha₁ ha₂ hac a₁ a₂
      -- Swap branches `1 ↔ 2` if needed so `f₁ 1` sees `h` and `f₁ 2` sees `k`.
      obtain ⟨f₁, hT₁, hflh₁, hflk₁, d1h, d2k⟩ :
          ∃ f₁ : ℕ → V, IsTree G x f₁ ∧ f₁ lh = h ∧ f₁ lk = k ∧
            G.dist (f₁ 1) h = 3 ∧ G.dist (f₁ 2) k = 3 := by
        rcases hty with e1h | e1k
        · have e2k : G.dist (f₀ 2) k = 3 := htz.resolve_left fun e2h =>
            hnot_both lh hlh_b.1 hlh_b.2 (hflh.symm ▸ e1h) (hflh.symm ▸ e2h)
          exact ⟨f₀, hT₀, hflh, hflk, e1h, e2k⟩
        · have e2h : G.dist (f₀ 2) h = 3 := htz.resolve_right fun e2k =>
            hnot_both lk hlk_b.1 hlk_b.2 (hflk.symm ▸ e1k) (hflk.symm ▸ e2k)
          refine ⟨f₀ ∘ swapAB, hT₀.comp isAut_swapAB, ?_, ?_, ?_, ?_⟩
          · change f₀ (swapAB lh) = h
            have : swapAB lh = lh := by unfold swapAB; split_ifs <;> omega
            rw [this, hflh]
          · change f₀ (swapAB lk) = k
            have : swapAB lk = lk := by unfold swapAB; split_ifs <;> omega
            rw [this, hflk]
          · change G.dist (f₀ (swapAB 1)) h = 3; rw [show swapAB 1 = 2 by decide]; exact e2h
          · change G.dist (f₀ (swapAB 2)) k = 3; rw [show swapAB 2 = 1 by decide]; exact e1k
      obtain ⟨uA, huA, huA', haA, hAh⟩ :=
        exists_horiz_of_dist_three hc hT₁ h1 h2 (by decide) (by decide) (by omega) hlh_b.2 (hflh₁.symm ▸ d1h)
      obtain ⟨uB, huB, huB', haB, hBk⟩ :=
        exists_horiz_of_dist_three hc hT₁ h1 h2 (by decide) (by decide) (by omega) hlk_b.2 (hflk₁.symm ▸ d2k)
      have huA_mem : uA ∈ [10, 11, 12, 13] := by
        have : uA < 14 := by unfold anc at haA; split_ifs at haA <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have huB_mem : uB ∈ [14, 15, 16, 17] := by
        have : 14 ≤ uB ∧ uB < 18 := by unfold anc at haB; split_ifs at haB <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hne_hk : lh ≠ lk := fun e => H.ne (hflh₁.symm.trans ((congrArg f₁ e).trans hflk₁))
      have hn3 := normT3_ok uA huA_mem uB huB_mem lh hlh lk hlk hne_hk
      rcases hres : normT3Code uA uB lh lk with ⟨code, q⟩
      rw [hres] at hn3
      obtain ⟨-, hq_mem, e10, e14, e18, eqk⟩ := hn3
      have hq_or : q = 19 ∨ q = 20 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem; exact hq_mem
      let f := f₁ ∘ fullAut code
      have hT : IsTree G x f := hT₁.comp (isAut_fullAut code)
      have hf18 : f 18 = h := by change f₁ (fullAut code 18) = h; rw [e18, hflh₁]
      have hfq : f q = k := by change f₁ (fullAut code q) = k; rw [eqk, hflk₁]
      have ha1018 : G.Adj (f 10) (f 18) := by
        change G.Adj (f₁ (fullAut code 10)) (f₁ (fullAut code 18)); rw [e10, e18]; exact hAh
      have ha14q : G.Adj (f 14) (f q) := by
        change G.Adj (f₁ (fullAut code 14)) (f₁ (fullAut code q)); rw [e14, eqk]; exact hBk
      have h4_le : 4 ≤ horiz G x 3 := by
        have := two_mul_le_horiz_of_tree hc hT (es := [(10, 18), (14, q)]) (by simp)
          (by intro e he; simp at he; rcases he with rfl | rfl
              · exact ⟨by omega, by omega, by omega, ha1018⟩
              · exact ⟨by omega, by omega, by omega, ha14q⟩)
        simpa using this
      have h3eq : horiz G x 3 = 4 := by omega
      have hb4 : surplus G x 4 = 0 := by omega
      have hhor_all := all_horiz_of_eq hc hT (es := [(10, 18), (14, q)]) (by simp)
        (by intro e he; simp at he; rcases he with rfl | rfl
            · exact ⟨by omega, by omega, by omega, ha1018⟩
            · exact ⟨by omega, by omega, by omega, ha14q⟩) (by simp; omega)
      have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(18, 1), (q, 2)] l := by
        intro l hl hl'
        by_cases h18 : l = 18
        · subst h18; rw [hf18, H.dh]; rcases hq_or with rfl | rfl <;> decide
        by_cases hql : l = q
        · subst hql; rw [hfq, H.dk]; rcases hq_or with rfl | rfl <;> decide
        · rw [H.cubic (f l) (fun e => h18 (hT.inj l hl' 18 (by decide) (e.trans hf18.symm)))
            (fun e => hql (hT.inj l hl' q (by omega) (e.trans hfq.symm)))]
          have hex0 : excessOf [(18, 1), (q, 2)] l = 0 := by
            simp [excessOf, Ne.symm h18, Ne.symm hql]
          rw [hex0]
      obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, -⟩ :=
        TreeChart.exists_labels hc hT (n := 45) (near := [(18, 1), (q, 2)])
          (hor := [(10, 18), (14, q)]) (rlist := []) hdeg_f (by simp)
          (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
          (by intro e he; simp at he; rcases he with rfl | rfl; exact ha1018; exact ha14q)
          hhor_all (by simp) (fun _ hm => by cases hm)
          (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr')
          (fun r' dr' hn2 => by
            have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr'; omega)
          (by simp only [List.map_nil, List.length_nil]; rcases hq_or with rfl | rfl <;> decide)
      have href : Completion.Refuted 45 [(18, 4), (q, 5)]
          (Completion.init 45 (TreeChart.E [(18, 1), (q, 2)] [(10, 18), (14, q)] []) cl 0 0) := by
        rcases hq_or with rfl | rfl
        · exact Certs.refuted_t3_19
        · exact Certs.refuted_t3_20
      exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by omega)
        ((hgt 18 (by decide)).trans hf18) ((hgt q (by omega)).trans hfq) href
    · -- **Subcase 2a (`t = 1`): `h` at depth 3 in `C`, `k` at depth 4 (`h₃ = 2, b₄ = 0`).**
      have hxk4 : G.dist x k = 4 := by have := H.diam.2 x k; omega
      have hid1 : horiz G x 3 + surplus G x 4 = 2 := by
        simp only [h1, h2, b2, b3, hxh3, hxk3, ↓reduceIte] at hid; omega
      obtain ⟨lh, hlh, hflh⟩ := hub_in_C hyh' hzh' hxh3
      have hlh_b : 18 ≤ lh ∧ lh < 22 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlh; omega
      -- Swap `1 ↔ 2` if needed so `f₁ 1` sees `h` and `f₁ 2` sees `k`.
      obtain ⟨f₁, hT₁, hflh₁, d1h, d2k⟩ :
          ∃ f₁ : ℕ → V, IsTree G x f₁ ∧ f₁ lh = h ∧
            G.dist (f₁ 1) h = 3 ∧ G.dist (f₁ 2) k = 3 := by
        rcases hty with e1h | e1k
        · have e2k : G.dist (f₀ 2) k = 3 := htz.resolve_left fun e2h => by
            obtain ⟨u₁, hu₁, hu₁', ha₁, a₁⟩ := exists_horiz_of_dist_three hc hT₀ h1 h2
              (by decide) (by decide) (by omega) hlh_b.2 (hflh.symm ▸ e1h)
            obtain ⟨u₂, hu₂, hu₂', ha₂, a₂⟩ := exists_horiz_of_dist_three hc hT₀ h1 h2
              (by decide) (by decide) (by omega) hlh_b.2 (hflh.symm ▸ e2h)
            have hac : anc lh = 3 := by unfold anc; split_ifs <;> omega
            exact H.false_of_two_branch_horiz_same hT₀ hu₁ hu₁' hu₂ hu₂' (by omega) hlh_b.2 ha₁ ha₂ hac a₁ a₂
          exact ⟨f₀, hT₀, hflh, e1h, e2k⟩
        · have e2h : G.dist (f₀ 2) h = 3 := htz.resolve_right fun e2k => by
            have := H.branch_unique_of_rim hc hT₀ (b₁ := 1) (b₂ := 2) (by decide) (by decide)
              (by decide) (by decide) hxk4 e1k e2k
            omega
          refine ⟨f₀ ∘ swapAB, hT₀.comp isAut_swapAB, ?_, ?_, ?_⟩
          · change f₀ (swapAB lh) = h
            have : swapAB lh = lh := by unfold swapAB; split_ifs <;> omega
            rw [this, hflh]
          · change G.dist (f₀ (swapAB 1)) h = 3; rw [show swapAB 1 = 2 by decide]; exact e2h
          · change G.dist (f₀ (swapAB 2)) k = 3; rw [show swapAB 2 = 1 by decide]; exact e1k
      obtain ⟨uA, huA, huA', haA, hAh⟩ :=
        exists_horiz_of_dist_three hc hT₁ h1 h2 (by decide) (by decide) (by omega) hlh_b.2 (hflh₁.symm ▸ d1h)
      have huA_mem : uA ∈ [10, 11, 12, 13] := by
        have : uA < 14 := by unfold anc at haA; split_ifs at haA <;> omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hn1 := normT1_ok uA huA_mem lh hlh
      generalize normT1Code uA lh = code at hn1
      obtain ⟨hcode_lt, e10, e18⟩ := hn1
      let f := f₁ ∘ fullAut code
      have hT : IsTree G x f := hT₁.comp (isAut_fullAut code)
      have hf2' : f 2 = f₁ 2 := by
        change f₁ (fullAut code 2) = f₁ 2; rw [(fullAut_fix_all hcode_lt).2.1]
      have hf18 : f 18 = h := by change f₁ (fullAut code 18) = h; rw [e18, hflh₁]
      have ha1018 : G.Adj (f 10) (f 18) := by
        change G.Adj (f₁ (fullAut code 10)) (f₁ (fullAut code 18)); rw [e10, e18]; exact hAh
      have h2_le : 2 ≤ horiz G x 3 := by
        have := two_mul_le_horiz_of_tree hc hT (es := [(10, 18)]) (by simp)
          (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha1018⟩)
        simpa using this
      have h3eq : horiz G x 3 = 2 := by omega
      have hb4 : surplus G x 4 = 0 := by omega
      have hhor_all := all_horiz_of_eq hc hT (es := [(10, 18)]) (by simp)
        (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha1018⟩)
        (by simp; omega)
      have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(18, 1)] l := by
        intro l hl hl'
        by_cases h18 : l = 18
        · subst h18; rw [hf18, H.dh]; decide
        · rw [H.cubic (f l) (fun e => h18 (hT.inj l hl' 18 (by decide) (e.trans hf18.symm)))
            (fun e => by have := (hT.dists_three hl hl').1; rw [e] at this; omega)]
          have hex0 : excessOf [(18, 1)] l = 0 := by simp [excessOf, Ne.symm h18]
          rw [hex0]
      obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, hRim⟩ :=
        TreeChart.exists_labels hc hT (n := 45) (near := [(18, 1)]) (hor := [(10, 18)]) (rlist := [])
          hdeg_f (by simp) (by intro e he; simp at he; subst he; decide)
          (by intro e he; simp at he; subst he; exact ha1018) hhor_all
          (by simp) (fun _ hm => by cases hm)
          (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr')
          (fun r' dr' hn2 => by
            have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr'; omega)
          (by simp only [List.map_nil, List.length_nil]; decide)
      obtain ⟨pk, hpk1, hpk2, hgpk, hbrk⟩ := hRim k hxk4
      obtain ⟨lk, hlk1, hlk2, hanck, hkq⟩ :=
        exists_parent_in_branch hc hT (b := 2) (by decide) (by decide) hxk4 (by rw [hf2']; exact d2k)
      have hpk_mem : pk ∈ branchRim 45 [(18, 1)] [(10, 18)] [] 2 := by
        simp only [branchRim, allRim, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
        exact ⟨⟨pk - 22, by omega, by omega⟩, (hbrk lk hlk1 hlk2 hkq).trans hanck⟩
      exact H.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) hpk2
        ((hgt 18 (by decide)).trans hf18) hgpk (Certs.refuted_t1 pk hpk_mem)
  · -- **Subcase 2b (`t = 2`): `k` at depth 3 in `C`, `h` at depth 4 (`h₃ = 2, b₄ = 1`).**
    have hxk3 : G.dist x k = 3 := (ht x hxh hxk).resolve_left hxh3
    have hxh4 : G.dist x h = 4 := by have := H.diam.2 x h; omega
    have hid2 : horiz G x 3 + surplus G x 4 = 3 := by
      simp only [h1, h2, b2, b3, hxh3, hxk3, ↓reduceIte] at hid; omega
    obtain ⟨lk, hlk, hflk⟩ := hub_in_C hyk' hzk' hxk3
    have hlk_b : 18 ≤ lk ∧ lk < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlk; omega
    -- Swap `1 ↔ 2` if needed so `f₁ 1` sees `k`, `f₁ 2` sees `h`, and both `f₁ 1, f₁ 2 ∈ W`.
    obtain ⟨f₁, hT₁, hflk₁, d1k, d2h, w1h, w1k, w2h, w2k⟩ :
        ∃ f₁ : ℕ → V, IsTree G x f₁ ∧ f₁ lk = k ∧
          G.dist (f₁ 1) k = 3 ∧ G.dist (f₁ 2) h = 3 ∧
          3 ≤ G.dist h (f₁ 1) ∧ 3 ≤ G.dist k (f₁ 1) ∧
          3 ≤ G.dist h (f₁ 2) ∧ 3 ≤ G.dist k (f₁ 2) := by
      rcases hty with e1h | e1k
      · have e2k : G.dist (f₀ 2) k = 3 := htz.resolve_left fun e2h => by
          have := H.branch_unique_of_rim hc hT₀ (b₁ := 1) (b₂ := 2) (by decide) (by decide)
            (by decide) (by decide) hxh4 e1h e2h
          omega
        refine ⟨f₀ ∘ swapAB, hT₀.comp isAut_swapAB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change f₀ (swapAB lk) = k
          have : swapAB lk = lk := by unfold swapAB; split_ifs <;> omega
          rw [this, hflk]
        · change G.dist (f₀ (swapAB 1)) k = 3; rw [show swapAB 1 = 2 by decide]; exact e2k
        · change G.dist (f₀ (swapAB 2)) h = 3; rw [show swapAB 2 = 1 by decide]; exact e1h
        · change 3 ≤ G.dist h (f₀ (swapAB 1)); rw [show swapAB 1 = 2 by decide]; exact hzh'
        · change 3 ≤ G.dist k (f₀ (swapAB 1)); rw [show swapAB 1 = 2 by decide]; exact hzk'
        · change 3 ≤ G.dist h (f₀ (swapAB 2)); rw [show swapAB 2 = 1 by decide]; exact hyh'
        · change 3 ≤ G.dist k (f₀ (swapAB 2)); rw [show swapAB 2 = 1 by decide]; exact hyk'
      · have e2h : G.dist (f₀ 2) h = 3 := htz.resolve_right fun e2k => by
          obtain ⟨u₁, hu₁, hu₁', ha₁, a₁⟩ := exists_horiz_of_dist_three hc hT₀ h1 h2
            (by decide) (by decide) (by omega) hlk_b.2 (hflk.symm ▸ e1k)
          obtain ⟨u₂, hu₂, hu₂', ha₂, a₂⟩ := exists_horiz_of_dist_three hc hT₀ h1 h2
            (by decide) (by decide) (by omega) hlk_b.2 (hflk.symm ▸ e2k)
          have hac : anc lk = 3 := by unfold anc; split_ifs <;> omega
          exact H.false_of_two_branch_horiz_same hT₀ hu₁ hu₁' hu₂ hu₂' (by omega) hlk_b.2 ha₁ ha₂ hac a₁ a₂
        exact ⟨f₀, hT₀, hflk, e1k, e2h, hyh', hyk', hzh', hzk'⟩
    obtain ⟨uA, huA, huA', haA, hAk⟩ :=
      exists_horiz_of_dist_three hc hT₁ h1 h2 (by decide) (by decide) (by omega) hlk_b.2 (hflk₁.symm ▸ d1k)
    have huA_mem : uA ∈ [10, 11, 12, 13] := by
      have : uA < 14 := by unfold anc at haA; split_ifs at haA <;> omega
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hn1 := normT1_ok uA huA_mem lk hlk
    generalize normT1Code uA lk = c₀ at hn1
    obtain ⟨hc₀_lt, e10, e18⟩ := hn1
    let f₂ := f₁ ∘ fullAut c₀
    have hT₂ : IsTree G x f₂ := hT₁.comp (isAut_fullAut c₀)
    have hf2_1 : f₂ 1 = f₁ 1 := by
      change f₁ (fullAut c₀ 1) = f₁ 1; rw [(fullAut_fix_all hc₀_lt).1]
    have hf2_2 : f₂ 2 = f₁ 2 := by
      change f₁ (fullAut c₀ 2) = f₁ 2; rw [(fullAut_fix_all hc₀_lt).2.1]
    have hf2_18 : f₂ 18 = k := by change f₁ (fullAut c₀ 18) = k; rw [e18, hflk₁]
    have ha1018₂ : G.Adj (f₂ 10) (f₂ 18) := by
      change G.Adj (f₁ (fullAut c₀ 10)) (f₁ (fullAut c₀ 18)); rw [e10, e18]; exact hAk
    -- `h₃ ≥ 2` and `h₃` even with `h₃ + b₄ = 3` forces `h₃ = 2` and `b₄ = 1`.
    have h2_le : 2 ≤ horiz G x 3 := by
      have := two_mul_le_horiz_of_tree hc hT₂ (es := [(10, 18)]) (by simp)
        (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha1018₂⟩)
      simpa using this
    obtain ⟨mh, hmh⟩ := even_horiz (G := G) x 3
    have h3eq : horiz G x 3 = 2 := by omega
    have b4 : surplus G x 4 = 1 := by omega
    -- Extract the unique rim fold `r` and prove it lies in branch `C` (`anc u = 3`).
    obtain ⟨r, dr, hr2, hruniq⟩ := surplus_one_unique hc (rfl : 4 = 3 + 1) b4
    obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt (by omega : 2 ≤ nbrAt G x r 3)
    obtain ⟨u₀, hu₀, hu₀', rfl⟩ := hT₂.cover₃ hc dp₁
    obtain ⟨v₀, hv₀, hv₀', rfl⟩ := hT₂.cover₃ hc dp₂
    have huv₀ : u₀ ≠ v₀ := fun e => hp12 (congrArg f₂ e)
    obtain ⟨hanc, hpar⟩ := fold_parents_of_tree hT₂ H.no4 H.no8 dr hu₀ hu₀' hv₀ hv₀' huv₀ a₁ a₂
    obtain ⟨u, v, hu, huv, hv, han, hpr, au, av⟩ :
        ∃ u v, 10 ≤ u ∧ u < v ∧ v < 22 ∧ anc u = anc v ∧ par u ≠ par v ∧
          G.Adj r (f₂ u) ∧ G.Adj r (f₂ v) := by
      rcases lt_or_gt_of_ne huv₀ with hlt | hgt
      · exact ⟨u₀, v₀, hu₀, hlt, hv₀', hanc, hpar, a₁, a₂⟩
      · exact ⟨v₀, u₀, hv₀, hgt, hu₀', hanc.symm, hpar.symm, a₂, a₁⟩
    -- A fold in branch `b ∈ {1, 2}` gives `b₃(f₂ b) ≥ 1`, forcing `t(f₂ b) = 3`, contradicting `C₈`!
    have hanc3 : anc u = 3 := by
      have ha_rng := anc_of_three u (by omega) hu
      have hb3_of_fold : 1 ≤ surplus G (f₂ (anc u)) 3 := by
        obtain ⟨y₀, hy₀, hyr, du', dv'⟩ := fold hc b2 H.no8 dr
          (hT₂.dists_three hu (by omega)).1 (hT₂.dists_three (by omega) hv).1
          (fun e => by have := hT₂.inj u (by omega) v hv e; omega) au.symm av.symm
        have hy_eq : y₀ = f₂ (anc u) := by
          have da1 : G.dist x (f₂ (anc u)) = 1 := (hT₂.dists_three hu (by omega)).2.2
          have dya : G.dist (f₂ (anc u)) (f₂ u) = 2 := hT₂.dist_anc hc hu (by omega)
          exact eq_of_dist_le_two hc b2 b3 (SimpleGraph.dist_eq_one_iff_adj.mpr hy₀) da1
            (hT₂.dists_three hu (by omega)).1 (by omega) (by omega)
        subst hy_eq
        have h2' := two_le_nbrAt du' dv' au av (fun e => by have := hT₂.inj u (by omega) v hv e; omega)
        have := sub_one_le_surplus (G := G) (y := f₂ (anc u)) (i := 2) (j := 3) rfl hyr
        omega
      by_contra hne3
      have h12 : anc u = 1 ∨ anc u = 2 := by omega
      rcases h12 with h1a | h2a
      · rw [h1a, hf2_1] at hb3_of_fold
        have hid1' := H.identity w1h w1k
        have hd1h : G.dist (f₁ 1) h = 3 := by split_ifs at hid1' <;> omega
        have := H.branch_unique_of_rim hc hT₁ (b₁ := 1) (b₂ := 2) (by decide) (by decide)
          (by decide) (by decide) hxh4 hd1h d2h
        omega
      · rw [h2a, hf2_2] at hb3_of_fold
        have hid2' := H.identity w2h w2k
        have hd2k : G.dist (f₁ 2) k = 3 := by split_ifs at hid2' <;> omega
        obtain ⟨w₂, hw₂, hw₂', haw₂, a2k⟩ := exists_horiz_of_dist_three hc hT₂ h1 h2
          (b := 2) (c := 18) (by decide) (by decide) (by decide) (by decide)
          (by rw [hf2_2, hf2_18]; exact hd2k)
        exact H.false_of_two_branch_horiz_same hT₂ (by decide) (by decide) hw₂ hw₂'
          (by decide) (by decide) (by decide) haw₂ (by decide) ha1018₂ a2k
    -- Since `anc u = anc v = 3`, `u < v`, and `par u ≠ par v`, `u ∈ {18, 19}` and `v ∈ {20, 21}`.
    have huv_C : u ∈ [18, 19] ∧ v ∈ [20, 21] := by
      have h18u : 18 ≤ u := by unfold anc at hanc3; split_ifs at hanc3 <;> omega
      have hpne : par u ≠ par v := hpr
      have hu20 : u < 20 := by
        by_contra hge
        have : par u = 9 := by unfold par; split_ifs <;> omega
        have : par v = 9 := by unfold par; split_ifs <;> omega
        omega
      have hv20 : 20 ≤ v := by
        by_contra hlt
        have : par u = 8 := by unfold par; split_ifs <;> omega
        have : par v = 8 := by unfold par; split_ifs <;> omega
        omega
      exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
             by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
    have hn2 := normT2Fold_ok u huv_C.1 v huv_C.2
    rcases hres : normT2FoldCode u v with ⟨c₁, fp⟩
    rw [hres] at hn2
    obtain ⟨hc₁_lt, hf10, hf18, hfp_mem, hfp1, hfp2⟩ := hn2
    have hfp_or : fp = (18, 20) ∨ fp = (19, 20) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp_mem; exact hfp_mem
    let f := f₂ ∘ fullAut c₁
    have hT : IsTree G x f := hT₂.comp (isAut_fullAut c₁)
    have hf_2 : f 2 = f₁ 2 := by
      change f₂ (fullAut c₁ 2) = f₁ 2; rw [(fullAut_fix_all hc₁_lt).2.1, hf2_2]
    have hf_18 : f 18 = k := by change f₂ (fullAut c₁ 18) = k; rw [hf18, hf2_18]
    have ha1018 : G.Adj (f 10) (f 18) := by
      change G.Adj (f₂ (fullAut c₁ 10)) (f₂ (fullAut c₁ 18)); rw [hf10, hf18]; exact ha1018₂
    have ar1 : G.Adj r (f fp.1) := by change G.Adj r (f₂ (fullAut c₁ fp.1)); rw [hfp1]; exact au
    have ar2 : G.Adj r (f fp.2) := by change G.Adj r (f₂ (fullAut c₁ fp.2)); rw [hfp2]; exact av
    have hhor_all := all_horiz_of_eq hc hT (es := [(10, 18)]) (by simp)
      (by intro e he; simp at he; subst he; exact ⟨by omega, by omega, by omega, ha1018⟩)
      (by simp; omega)
    have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(18, 2)] l := by
      intro l hl hl'
      by_cases h18 : l = 18
      · subst h18; rw [hf_18, H.dk]; decide
      · rw [H.cubic (f l)
          (fun e => by have := (hT.dists_three hl hl').1; rw [e] at this; omega)
          (fun e => h18 (hT.inj l hl' 18 (by decide) (e.trans hf_18.symm)))]
        have hex0 : excessOf [(18, 2)] l = 0 := by simp [excessOf, Ne.symm h18]
        rw [hex0]
    obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, hRim⟩ :=
      TreeChart.exists_labels hc hT (n := 45) (near := [(18, 2)]) (hor := [(10, 18)])
        (rlist := [(r, fp)]) hdeg_f (by simp)
        (by intro e he; simp at he; subst he; decide)
        (by intro e he; simp at he; subst he; exact ha1018) hhor_all
        (by simp)
        (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; dsimp only
            rcases hfp_or with rfl | rfl
            · exact ⟨dr, by decide, by decide, by decide, rfl, ar1, ar2⟩
            · exact ⟨dr, by decide, by decide, by decide, rfl, ar1, ar2⟩)
        (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr')
        (fun r' dr' hn2 => by
          by_contra hne
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hne
          have := hruniq r' dr' hne; omega)
        (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
            rcases hfp_or with rfl | rfl <;> decide)
    obtain ⟨ph, hph1, hph2, hgph, hbrh⟩ := hRim h hxh4
    obtain ⟨lh, hlh1, hlh2, hanch, hhq⟩ :=
      exists_parent_in_branch hc hT (b := 2) (by decide) (by decide) hxh4 (by rw [hf_2]; exact d2h)
    have hph_mem : ph ∈ branchRim 45 [(18, 2)] [(10, 18)] [fp] 2 := by
      simp only [branchRim, allRim, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨ph - 22, by omega, by omega⟩, (hbrh lh hlh1 hlh2 hhq).trans hanch⟩
    have href : Completion.Refuted 45 [(ph, 4), (18, 5)]
        (Completion.init 45 (TreeChart.E [(18, 2)] [(10, 18)] [fp]) cl 0 0) := by
      rcases hfp_or with rfl | rfl
      · exact Certs.refuted_t2_18_20 ph hph_mem
      · exact Certs.refuted_t2_19_20 ph hph_mem
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 (by decide)
      hgph ((hgt 18 (by decide)).trans hf_18) href

end Hyp

/-- **Order `45` with mixed hubs (degrees four and five) has a `C₄` or a `C₈`.** -/
theorem false_of_45 {h k : V} (hdiam : DiamLE G 4) (dh : G.degree h = 4) (dk : G.degree k = 5)
    (hcubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hcard : Fintype.card V = 45) : False := by
  let H : Hyp G h k := ⟨hdiam, dh, dk, hcubic, no4, no8, hcard⟩
  by_cases ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w → G.dist w h = 3 ∨ G.dist w k = 3
  · exact H.false_of_not0 ht
  · push Not at ht
    obtain ⟨x, hxh, hxk, hne_h, hne_k⟩ := ht
    have dh4 : G.dist x h = 4 := by
      have := hdiam.2 x h; rw [SimpleGraph.dist_comm] at hxh; omega
    have dk4 : G.dist x k = 4 := by
      have := hdiam.2 x k; rw [SimpleGraph.dist_comm] at hxk; omega
    exact H.false_of_t0 dh4 dk4

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub45
