import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Basic
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Normalize
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart

/-!
# Two degree-four hubs at order 42: case `t = 0`

No W-root `x` can see neither hub at distance three (`Hyp.false_of_t0`). At such an `x`, every
neighbour of `x` is also a W-root (`surplus G y 3 ≤ 1`), so each branch contains at most one rim
fold (`b₄ ≤ 3`). The deficit equation `4 b₃ + h₃ + b₄ = 4` leaves three subcases:

* `b₃ = 1, h₃ = 0, b₄ = 0`: the merged tree with 21 rim vertices (`CertsT0.refuted_m0`);
* `b₃ = 0, h₃ = 2, b₄ = 2`: two rim folds in distinct branches and one layer-three horizontal edge,
  normalizing to `11` orbits (`CertsT0.refuted_1h2f`);
* `b₃ = 0, h₃ = 4, b₄ = 0`: two layer-three horizontal edges and no folds, normalizing to `21`
  orbits (`CertsT0.refuted_2h0f`).

All `33` certificates are hub-independent across all rim vertices.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42

open SimpleGraph Finset RootedTree TreeChart Normalize CertsT0

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Closed-form branch permutation index sending branch `b₁ ∈ {0, 1, 2}` to `0` and
`b₂ ∈ {0, 1, 2}` (`b₂ ≠ b₁`) to `1` under `branchPerm p` (`branchPerm p 1 = b₁ + 1`,
`branchPerm p 2 = b₂ + 1`). -/
private def bpCode (b₁ b₂ : ℕ) : ℕ :=
  match b₁, b₂ with
  | 0, 1 => 0
  | 1, 0 => 1
  | 0, 2 => 2
  | 1, 2 => 3
  | 2, 0 => 4
  | _, _ => 5

/-- Closed-form `leafAut` bits for branch `b ∈ {0, 1, 2}` sending leaf `10 + 4*b` to `10 + 4*b + off`
(`off < 4`). -/
private def leafBits (b off : ℕ) : ℕ :=
  let s := off / 2
  let l0 := off % 2
  (s <<< (3 * b)) ||| (l0 <<< (3 * b + 1 + s))

/-- Closed-form normalization of any single layer-three edge `(a, b)` to `(10, 11)`, `(10, 12)`,
or `(10, 14)`. -/
private def normOneEdge (a b : ℕ) : ℕ × (ℕ × ℕ) :=
  let ba := (a - 10) / 4; let oa := (a - 10) % 4
  let bb := (b - 10) / 4; let ob := (b - 10) % 4
  if ba = bb then
    let p := bpCode ba (if ba = 0 then 1 else 0)
    if oa / 2 = ob / 2 then
      (512 * p + leafBits 0 oa, (10, 11))
    else
      let sb := ob / 2; let lb := ob % 2
      let bits := leafBits 0 oa ||| (lb <<< (1 + sb))
      (512 * p + bits, (10, 12))
  else
    let p := bpCode ba bb
    (512 * p + (leafBits 0 oa ||| leafBits 1 ob), (10, 14))

private theorem normOneEdge_ok : ∀ a ∈ parents, ∀ b ∈ parents, a < b →
    let r := normOneEdge a b
    r.2 ∈ [(10, 11), (10, 12), (10, 14)] ∧ normEdge (fullAut r.1) r.2 = (a, b) := by
  decide +kernel

/-- Closed-form normalization of two rim folds `(u₁, v₁)` and `(u₂, v₂)` in distinct branches to
`[(10, 12), (14, 16)]`. -/
private def normTwoFolds (u₁ v₁ u₂ v₂ : ℕ) : ℕ :=
  let b1 := (u₁ - 10) / 4; let b2 := (u₂ - 10) / 4
  let p := bpCode b1 b2
  let bits1 := (((u₁ - 10) % 2) <<< 1) ||| (((v₁ - 10) % 2) <<< 2)
  let bits2 := (((u₂ - 10) % 2) <<< 4) ||| (((v₂ - 10) % 2) <<< 5)
  512 * p + (bits1 ||| bits2)

private theorem normTwoFolds_ok : ∀ f₁ ∈ validFolds, ∀ f₂ ∈ validFolds, anc f₁.1 ≠ anc f₂.1 →
    mapsEdgeSet (fullAut (normTwoFolds f₁.1 f₁.2 f₂.1 f₂.2)) [(10, 12), (14, 16)] [f₁, f₂] = true := by
  decide +kernel

private theorem mem_validFolds : ∀ a ∈ parents, ∀ b ∈ parents, a < b →
    anc a = anc b → par a ≠ par b → (a, b) ∈ validFolds := by decide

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

/-- For any `Nodup` list `es` of layer-three horizontal edges of `IsTree G x f`,
`2 * es.length ≤ horiz G x 3`. -/
theorem two_mul_le_horiz_of_tree {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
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

/-- If `2 * es.length = horiz G x 3`, then every layer-three horizontal edge lies in `es`. -/
theorem all_horiz_of_eq {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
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

/-- If `2 * es.length < horiz G x 3`, there is a layer-three horizontal edge not in `es`. -/
theorem exists_new_horiz {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {es : List (ℕ × ℕ)} (_hnd : es.Nodup)
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2))
    (hlt : 2 * es.length < horiz G x 3) :
    ∃ a b, 10 ≤ a ∧ a < b ∧ b < 22 ∧ (a, b) ∉ es ∧ G.Adj (f a) (f b) := by
  have : DecidableEq V := Classical.decEq V
  by_contra hno
  push Not at hno
  have hvalid3 : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 :=
    fun e he => let h := hvalid e he; ⟨h.1, h.2.1, h.2.2.1⟩
  have hle_pt : ∀ l ∈ parents.toFinset, nbrAt G x (f l) 3 ≤ pairDeg es l := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_parents_iff.mp (List.mem_toFinset.mp hl)
    let E : Finset V :=
      ((es.filter fun e => decide (e.1 = l ∨ e.2 = l)).map
        fun e => if e.1 = l then f e.2 else f e.1).toFinset
    have hEcard : #E ≤ pairDeg es l :=
      (List.toFinset_card_le _).trans (by rw [List.length_map]; rfl)
    have hsub : (layer G x 3).filter (G.Adj (f l)) ⊆ E := by
      intro w hw
      rw [mem_filter, mem_layer] at hw
      obtain ⟨j, hj1, hj2, rfl⟩ := hT.cover₃ hc hw.1
      have hlj : l ≠ j := fun e => G.irrefl (e ▸ hw.2)
      simp only [E, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hlj with hlt' | hgt'
      · have hmem : (l, j) ∈ es := by
          by_contra hnm; exact hno l j hl1 hlt' hj2 hnm hw.2
        exact ⟨(l, j), ⟨hmem, Or.inl rfl⟩, by simp⟩
      · have hmem : (j, l) ∈ es := by
          by_contra hnm; exact hno j l hj1 hgt' hl2 hnm hw.2.symm
        exact ⟨(j, l), ⟨hmem, Or.inr rfl⟩, by simp [Nat.ne_of_lt hgt']⟩
    exact (card_le_card hsub).trans hEcard
  have hsum_h := sum_image_eq_horiz hT parents.toFinset
    (fun l hl => (mem_parents_iff.mp (List.mem_toFinset.mp hl)).2)
    (fun w => ⟨fun hw => by
        obtain ⟨l, hl1, hl2, rfl⟩ := hT.cover₃ hc hw
        exact ⟨l, List.mem_toFinset.mpr (mem_parents_iff.mpr ⟨hl1, hl2⟩), rfl⟩,
      fun ⟨l, hl, heq⟩ => by
        subst heq
        obtain ⟨hl1, hl2⟩ := mem_parents_iff.mp (List.mem_toFinset.mp hl)
        exact (hT.dists_three hl1 hl2).1⟩)
  have hge : horiz G x 3 ≤ 2 * es.length := by
    rw [← hsum_h, ← sum_pairDeg_eq hvalid3]
    exact sum_le_sum hle_pt
  omega

/-- Extract the exact undirected pairs matching `mapsEdgeSet σ src dst = true`. -/
theorem normEdge_eq_iff {σ : ℕ → ℕ} {e d : ℕ × ℕ} (h : normEdge σ e = d) :
    (σ e.1 = d.1 ∧ σ e.2 = d.2) ∨ (σ e.1 = d.2 ∧ σ e.2 = d.1) := by
  unfold normEdge at h
  dsimp only at h
  split_ifs at h
  · exact Or.inl (Prod.mk.inj h)
  · exact Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer an undirected adjacency across `f ∘ σ` when `normEdge σ e = d`. -/
theorem adj_of_normEdge {f : ℕ → V} {σ : ℕ → ℕ} {e d : ℕ × ℕ}
    (h : normEdge σ e = d) (hadj : G.Adj (f d.1) (f d.2)) :
    G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2) := by
  rcases normEdge_eq_iff h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change G.Adj (f (σ e.1)) (f (σ e.2)); rw [h1, h2]; exact hadj
  · change G.Adj (f (σ e.1)) (f (σ e.2)); rw [h1, h2]; exact hadj.symm

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer a complete horizontal edge set `dst` under `IsAut σ` when `mapsEdgeSet σ src dst = true`. -/
theorem horiz_transfer {x : V} {f : ℕ → V} (_hT : IsTree G x f) {σ : ℕ → ℕ} (hσ : IsAut σ)
    {src dst : List (ℕ × ℕ)} (hmap : mapsEdgeSet σ src dst = true)
    (hsrc_valid : ∀ e ∈ src, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hdst_adj : ∀ d ∈ dst, G.Adj (f d.1) (f d.2))
    (hdst_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ dst) :
    (∀ e ∈ src, G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2)) ∧
    (∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj ((f ∘ σ) a) ((f ∘ σ) b) → (a, b) ∈ src) := by
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, hbwd⟩ := hmap
  constructor
  · intro e he
    have hmem : normEdge σ e ∈ dst := hfwd e he
    exact adj_of_normEdge rfl (hdst_adj _ hmem)
  · intro a b ha hab hb hadj
    obtain ⟨-, hm, hinj, -⟩ := hσ
    have hsa_lt : σ a < 22 := (hm a (by omega)).1
    have hsb_lt : σ b < 22 := (hm b hb).1
    have hsa_10 : 10 ≤ σ a := ten_le_of_lay (σ a) hsa_lt ((hm a (by omega)).2.1.trans (lay_three a (by omega) ha))
    have hsb_10 : 10 ≤ σ b := ten_le_of_lay (σ b) hsb_lt ((hm b hb).2.1.trans (lay_three b hb (by omega)))
    have hne : σ a ≠ σ b := fun e => by have := hinj a (by omega) b hb e; omega
    have hmem_dst : normEdge σ (a, b) ∈ dst := by
      unfold normEdge
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [Nat.le_of_lt hlt, ↓reduceIte]
        exact hdst_all (σ a) (σ b) hsa_10 hlt hsb_lt hadj
      · have hng : ¬(σ a ≤ σ b) := by omega
        simp only [hng, ↓reduceIte]
        exact hdst_all (σ b) (σ a) hsb_10 hgt hsa_lt hadj.symm
    obtain ⟨e, he, hne_eq⟩ := hbwd _ hmem_dst
    have hv := hsrc_valid e he
    have h1 := normEdge_eq_iff (hne_eq.trans rfl)
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · unfold normEdge at e1 e2; dsimp only at e1 e2
      split_ifs at e1 e2
      · have : e.1 = a := hinj e.1 (by omega) a (by omega) e1
        have : e.2 = b := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega)
        rwa [← this]
      · have : e.1 = b := hinj e.1 (by omega) b hb e1
        have : e.2 = a := hinj e.2 hv.2.2 a (by omega) e2
        omega
    · unfold normEdge at e1 e2; dsimp only at e1 e2
      split_ifs at e1 e2
      · have : e.1 = b := hinj e.1 (by omega) b hb e1
        have : e.2 = a := hinj e.2 hv.2.2 a (by omega) e2
        omega
      · have : e.1 = a := hinj e.1 (by omega) a (by omega) e1
        have : e.2 = b := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega)
        rwa [← this]

/-- Transfer a fold list `rlist` under `IsAut σ` when `mapsEdgeSet σ src (rlist.map Prod.snd) = true`. -/
theorem fold_transfer {x : V} {f : ℕ → V} (hT : IsTree G x f) {σ : ℕ → ℕ} (hσ : IsAut σ)
    {src : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hsrc_valid : ∀ e ∈ src, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hmap : mapsEdgeSet σ src (rlist.map Prod.snd) = true)
    (hsrc_nodup : src.Nodup) (hno4 : ¬HasCycleOfLength G 4) :
    ∃ rlist' : List (V × ℕ × ℕ), rlist'.map Prod.snd = src ∧
      (rlist'.map Prod.fst).Nodup ∧
      (∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
        anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 ((f ∘ σ) t.2.1) ∧ G.Adj t.1 ((f ∘ σ) t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist'.map Prod.fst) := by
  classical
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, hbwd⟩ := hmap
  -- For each `e ∈ src`, `normEdge σ e ∈ rlist.map Prod.snd`, so some `t ∈ rlist` has `t.2 = normEdge σ e`.
  have hpick : ∀ e : ℕ × ℕ, ∃ v : V,
      e ∈ src → ∃ t ∈ rlist, t.1 = v ∧ t.2 = normEdge σ e := by
    intro e
    by_cases he : e ∈ src
    · have hm := hfwd e he
      obtain ⟨t, ht, hte⟩ := List.mem_map.mp hm
      exact ⟨t.1, fun _ => ⟨t, ht, rfl, hte⟩⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose pick hpick_spec using hpick
  let rlist' : List (V × ℕ × ℕ) := src.map fun e => (pick e, e)
  have hmap_snd : rlist'.map Prod.snd = src := by simp [rlist', Function.comp_def]
  have hnorm_inj : ∀ e₁ ∈ src, ∀ e₂ ∈ src, normEdge σ e₁ = normEdge σ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨-, -, hinj, -⟩ := hσ
    have v1 := hsrc_valid e₁ he₁; have v2 := hsrc_valid e₂ he₂
    rcases normEdge_eq_iff heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2.1 _ v2.2.2.1 h2)
      · have := hinj _ (by omega) _ v2.2.2.1 h1; have := hinj _ v1.2.2.1 _ (by omega) h2; omega
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · have := hinj _ (by omega) _ v2.2.2.1 h1; have := hinj _ v1.2.2.1 _ (by omega) h2; omega
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2.1 _ v2.2.2.1 h2)
  have hpick_nodup : (rlist'.map Prod.fst).Nodup := by
    simp only [rlist', List.map_map, Function.comp_def]
    refine hsrc_nodup.map_on ?_
    intro e₁ he₁ e₂ he₂ hpeq
    obtain ⟨t₁, ht₁, h1v, h1e⟩ := hpick_spec e₁ he₁
    obtain ⟨t₂, ht₂, h2v, h2e⟩ := hpick_spec e₂ he₂
    have ht12 : t₁ = t₂ := by
      have hm1 : t₁ ∈ rlist := ht₁; have hm2 : t₂ ∈ rlist := ht₂
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hm1
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hm2
      have hfv : (rlist.map Prod.fst)[i₁]'(by simpa using hi₁) =
          (rlist.map Prod.fst)[i₂]'(by simpa using hi₂) := by
        simp [h1v, h2v, hpeq]
      have hieq : i₁ = i₂ :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hr_nodup)
          (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) hfv)
      subst hieq; rfl
    rw [ht12] at h1e
    exact hnorm_inj e₁ he₁ e₂ he₂ (h1e.symm.trans h2e)
  refine ⟨rlist', hmap_snd, hpick_nodup, ?_, ?_⟩
  · intro t ht
    simp only [rlist', List.mem_map] at ht
    obtain ⟨e, he, rfl⟩ := ht
    obtain ⟨t₀, ht₀, htv, hte⟩ := hpick_spec e he
    have hv := hsrc_valid e he
    have hv0 := hr_valid t₀ ht₀
    refine ⟨htv ▸ hv0.1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ?_, ?_⟩
    · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.1
      · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.2
    · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.2
      · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.1
  · intro r dr hnr
    have hm := hr_all r dr hnr
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hm
    have hmem_snd : t₀.2 ∈ rlist.map Prod.snd := List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
    obtain ⟨e, he, heq⟩ := hbwd t₀.2 hmem_snd
    obtain ⟨t₁, ht₁, h1v, h1e⟩ := hpick_spec e he
    -- `t₁.2 = normEdge σ e = t₀.2`; by no `C₄`, `t₁.1 = t₀.1`!
    have ht12_eq : t₁.1 = t₀.1 := by
      by_contra hne
      have hv0 := hr_valid t₀ ht₀
      have hv1 := hr_valid t₁ ht₁
      have hteq : t₁.2 = t₀.2 := h1e.trans heq
      rw [hteq] at hv1
      exact fold_pair_ne hT hno4 hne (by omega) hv0.2.2.2.1 (by omega)
        hv1.2.2.2.2.1 hv1.2.2.2.2.2 hv0.2.2.2.2.1 hv0.2.2.2.2.2
    simp only [rlist', List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨e, he, h1v.symm.trans ht12_eq⟩

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Case `t = 0`: no W-root can be at distance four from both hubs.** -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  classical
  have hc := H.conn
  have hxh' : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hxk' : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hid := H.identity hxh' hxk'
  rw [H.excess_eq_zero hxh hxk, add_zero] at hid
  obtain ⟨m2, hm2⟩ := even_horiz (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have cub3 : ∀ {v}, G.dist x v ≤ 3 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv => cub3 (by omega)
  -- Subcase 1: `b₃ = 1` (merged tree, `h₃ = 0, b₄ = 0`).
  by_cases hb3 : surplus G x 3 = 1
  · obtain ⟨kh0, hkh0⟩ := even_horiz (G := G) x 3
    have h3 : horiz G x 3 = 0 := by omega
    have b4 : surplus G x 4 = 0 := by omega
    obtain ⟨f, hM⟩ := MergedTree.exists_mtree hc cub2 h1 h2 b2 H.no4 hb3
    obtain ⟨g, -, hErange, hE, hCl, hfar, hsurj, -⟩ :=
      MergedChart.exists_labels hc hM (n := 42) (near := []) (hor := []) (rlist := [])
        (fun l hl hl' => by simp [excessOf]; exact cub3 (by rw [hM.dist_three hl hl']))
        List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
        (fun a b ha hab hb hadj => absurd hadj
          (not_adj_of_horiz_eq_zero h3 (hM.dist_three ha (by omega)) (hM.dist_three (by omega) hb)))
        (by simp) (fun _ hm => by cases hm)
        (fun r dr => by
          have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega)
        (by change 21 + 0 + (MergedChart.freshSlots [] [] []).length = 42; decide)
    obtain ⟨ph, hph1, hph2, hgph⟩ := hsurj h hxh
    obtain ⟨pk, hpk1, hpk2, hgpk⟩ := hsurj k hxk
    have hph_m : ph ∈ mRim := List.mem_map.mpr ⟨ph - 21, List.mem_range.mpr (by omega), by omega⟩
    have hpk_m : pk ∈ mRim := List.mem_map.mpr ⟨pk - 21, List.mem_range.mpr (by omega), by omega⟩
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
      (refuted_m0 ph pk hph_m hpk_m)
  -- Subcase 2: `b₃ = 0` (`h₃ + b₄ = 4` with `h₃` even).
  have b3 : surplus G x 3 = 0 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (cub2 (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f₀, hT₀, -, -, -⟩ := exists_isTree hc cub2 h1 h2 b2 b3 ha hb hc' hab hac hbc
  -- Every neighbour `y` of `x` is a W-root, so `surplus G y 3 ≤ 1`: at most one fold per branch.
  have wr : ∀ {y}, G.Adj x y → 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y := fun {y} hy => by
    have t1 := dist_le_dist_add hc x y h
    have t2 := dist_le_dist_add hc x y k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy] at t1 t2
    rw [SimpleGraph.dist_comm (u := h), SimpleGraph.dist_comm (u := k)]
    omega
  have one_fold_per_branch : ∀ {r₁ r₂ : V} {u₁ v₁ u₂ v₂ : ℕ},
      r₁ ≠ r₂ → G.dist x r₁ = 4 → G.dist x r₂ = 4 →
      10 ≤ u₁ → u₁ < v₁ → v₁ < 22 → 10 ≤ u₂ → u₂ < v₂ → v₂ < 22 →
      G.Adj r₁ (f₀ u₁) → G.Adj r₁ (f₀ v₁) → G.Adj r₂ (f₀ u₂) → G.Adj r₂ (f₀ v₂) →
      anc u₁ ≠ anc u₂ := by
    intro r₁ r₂ u₁ v₁ u₂ v₂ hr dr₁ dr₂ hu₁ huv₁ hv₁ hu₂ huv₂ hv₂ a₁ b₁ a₂ b₂ hanc_eq
    have n1 : f₀ u₁ ≠ f₀ v₁ := fun e => by have := hT₀.inj u₁ (by omega) v₁ hv₁ e; omega
    have n2 : f₀ u₂ ≠ f₀ v₂ := fun e => by have := hT₀.inj u₂ (by omega) v₂ hv₂ e; omega
    obtain ⟨y₁, hy₁, hyr₁, d1u, d1v⟩ := fold hc b2 H.no8 dr₁
      (hT₀.dists_three hu₁ (by omega)).1 (hT₀.dists_three (by omega) hv₁).1 n1 a₁.symm b₁.symm
    obtain ⟨y₂, hy₂, hyr₂, d2u, d2v⟩ := fold hc b2 H.no8 dr₂
      (hT₀.dists_three hu₂ (by omega)).1 (hT₀.dists_three (by omega) hv₂).1 n2 a₂.symm b₂.symm
    have ey₁ : y₁ = f₀ (anc u₁) := by
      have ha1 := (anc_of_three u₁ (by omega) hu₁).1; have ha2 := (anc_of_three u₁ (by omega) hu₁).2.1
      have da : G.dist x (f₀ (anc u₁)) = 1 := (hT₀.dists_three hu₁ (by omega)).2.2
      exact eq_of_dist_le_two hc b2 b3 (SimpleGraph.dist_eq_one_iff_adj.mpr hy₁) da
        (hT₀.dists_three hu₁ (by omega)).1 (by omega) (by rw [hT₀.dist_anc hc hu₁ (by omega)])
    have ey₂ : y₂ = f₀ (anc u₂) := by
      have da : G.dist x (f₀ (anc u₂)) = 1 := (hT₀.dists_three hu₂ (by omega)).2.2
      exact eq_of_dist_le_two hc b2 b3 (SimpleGraph.dist_eq_one_iff_adj.mpr hy₂) da
        (hT₀.dists_three hu₂ (by omega)).1 (by omega) (by rw [hT₀.dist_anc hc hu₂ (by omega)])
    have hy12 : y₁ = y₂ := by rw [ey₁, ey₂, hanc_eq]
    subst hy12
    have m₁ := two_le_nbrAt d1u d1v a₁ b₁ n1
    have m₂ := two_le_nbrAt d2u d2v a₂ b₂ n2
    have h2s := two_le_surplus (rfl : 3 = 2 + 1) hr hyr₁ hyr₂ m₁ m₂
    have hyid := H.identity (wr hy₁).1 (wr hy₁).2
    have hyex := H.excess_le y₁
    omega
  -- Hence `surplus G x 4 ≤ 3`: 4 fold vertices would force two in the same branch.
  have hb4_le : surplus G x 4 ≤ 3 := by
    by_contra hgt
    classical
    let F : Finset V := (layer G x 4).filter fun r => 2 ≤ nbrAt G x r 3
    have hF_eq : surplus G x 4 = #F := by
      unfold surplus
      have : ∀ r ∈ layer G x 4, nbrAt G x r 3 - 1 = if 2 ≤ nbrAt G x r 3 then 1 else 0 := by
        intro r hr
        have hle := nbrAt_le_two_of_tree hc hT₀ H.no4 H.no8 (mem_layer.mp hr)
        split_ifs <;> omega
      rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    have hF4 : 4 ≤ #F := by omega
    -- Map each `r ∈ F` to its branch in `{1, 2, 3}` (impossible by pigeonhole!).
    have hex_br : ∀ r ∈ F, ∃ b ∈ ({1, 2, 3} : Finset ℕ), ∃ u v,
        10 ≤ u ∧ u < v ∧ v < 22 ∧ anc u = b ∧ G.Adj r (f₀ u) ∧ G.Adj r (f₀ v) := by
      intro r hr
      rw [mem_filter, mem_layer] at hr
      obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt hr.2
      obtain ⟨u₀, hu₀, hu₀', rfl⟩ := hT₀.cover₃ hc dp₁
      obtain ⟨v₀, hv₀, hv₀', rfl⟩ := hT₀.cover₃ hc dp₂
      have huv : u₀ ≠ v₀ := fun e => hp12 (congrArg f₀ e)
      obtain ⟨hanc, -⟩ := fold_parents_of_tree hT₀ H.no4 H.no8 hr.1 hu₀ hu₀' hv₀ hv₀' huv a₁ a₂
      have hb_mem : anc u₀ ∈ ({1, 2, 3} : Finset ℕ) := by
        have := (anc_of_three u₀ hu₀' hu₀).1; have := (anc_of_three u₀ hu₀' hu₀).2.1
        simp only [mem_insert, mem_singleton]; omega
      rcases lt_or_gt_of_ne huv with hlt | hgt'
      · exact ⟨anc u₀, hb_mem, u₀, v₀, hu₀, hlt, hv₀', rfl, a₁, a₂⟩
      · exact ⟨anc u₀, hb_mem, v₀, u₀, hv₀, hgt', hu₀', hanc.symm, a₂, a₁⟩
    choose br hbr_mem u_of v_of hu_of huv_of hv_of hanc_of ha_of hb_of using hex_br
    have hbr_inj : Set.InjOn (fun r => if h : r ∈ F then br r h else 0) F := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe] at hr₁ hr₂
      simp only [hr₁, hr₂, ↓reduceDIte] at heq
      by_contra hne
      have dr₁ := mem_layer.mp (mem_filter.mp hr₁).1
      have dr₂ := mem_layer.mp (mem_filter.mp hr₂).1
      have hne_anc := one_fold_per_branch hne dr₁ dr₂ (hu_of r₁ hr₁) (huv_of r₁ hr₁) (hv_of r₁ hr₁)
        (hu_of r₂ hr₂) (huv_of r₂ hr₂) (hv_of r₂ hr₂) (ha_of r₁ hr₁) (hb_of r₁ hr₁)
        (ha_of r₂ hr₂) (hb_of r₂ hr₂)
      rw [hanc_of r₁ hr₁, hanc_of r₂ hr₂] at hne_anc
      exact hne_anc heq
    have hcard_le : #F ≤ #({1, 2, 3} : Finset ℕ) :=
      Finset.card_le_card_of_injOn (fun r => if h : r ∈ F then br r h else 0)
        (fun r hr => by
          rw [Finset.mem_coe] at hr ⊢
          simp only [hr, ↓reduceDIte]; exact hbr_mem r hr) hbr_inj
    have h3 : #({1, 2, 3} : Finset ℕ) = 3 := by decide
    omega
  obtain ⟨kh, hkh⟩ := even_horiz (G := G) x 3
  -- Now either `(h₃, b₄) = (2, 2)` or `(h₃, b₄) = (4, 0)`.
  by_cases h22 : horiz G x 3 = 2
  · -- **Subcase 2a: `h₃ = 2, b₄ = 2` (one horizontal edge, two folds in distinct branches).**
    have b4 : surplus G x 4 = 2 := by omega
    obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
    have hle₁ := nbrAt_le_two_of_tree hc hT₀ H.no4 H.no8 dr₁
    obtain ⟨r₂, hr12, dr₂, n₂⟩ := exists_second (rfl : 4 = 3 + 1) dr₁ (by omega) (by omega)
    have hle₂ := nbrAt_le_two_of_tree hc hT₀ H.no4 H.no8 dr₂
    have extract_fold : ∀ {r : V}, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 →
        ∃ e ∈ validFolds, G.Adj r (f₀ e.1) ∧ G.Adj r (f₀ e.2) := by
      intro r dr nr
      obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt nr
      obtain ⟨u₀, hu₀, hu₀', rfl⟩ := hT₀.cover₃ hc dp₁
      obtain ⟨v₀, hv₀, hv₀', rfl⟩ := hT₀.cover₃ hc dp₂
      have huv : u₀ ≠ v₀ := fun e => hp12 (congrArg f₀ e)
      obtain ⟨hanc, hpar⟩ := fold_parents_of_tree hT₀ H.no4 H.no8 dr hu₀ hu₀' hv₀ hv₀' huv a₁ a₂
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨(u₀, v₀), mem_validFolds u₀ (mem_parents_iff.mpr ⟨hu₀, hu₀'⟩)
          v₀ (mem_parents_iff.mpr ⟨hv₀, hv₀'⟩) hlt hanc hpar, a₁, a₂⟩
      · exact ⟨(v₀, u₀), mem_validFolds v₀ (mem_parents_iff.mpr ⟨hv₀, hv₀'⟩)
          u₀ (mem_parents_iff.mpr ⟨hu₀, hu₀'⟩) hgt hanc.symm hpar.symm, a₂, a₁⟩
    obtain ⟨e₁, he₁, a₁1, a₁2⟩ := extract_fold dr₁ n₁
    obtain ⟨e₂, he₂, a₂1, a₂2⟩ := extract_fold dr₂ n₂
    have hv_e : ∀ e ∈ validFolds, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 := by decide
    have hne_anc : anc e₁.1 ≠ anc e₂.1 :=
      one_fold_per_branch hr12.symm dr₁ dr₂ (hv_e e₁ he₁).1 (hv_e e₁ he₁).2.1 (hv_e e₁ he₁).2.2
        (hv_e e₂ he₂).1 (hv_e e₂ he₂).2.1 (hv_e e₂ he₂).2.2 a₁1 a₁2 a₂1 a₂2
    -- All fold vertices are `{r₁, r₂}`.
    have hr_all₀ : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ ([r₁, r₂] : List V) := by
      intro r dr nr
      by_contra hnm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      have h3 : 3 ≤ surplus G x 4 := by
        have hsub : ({r₁, r₂, r} : Finset V) ⊆ layer G x 4 := by
          intro w hw; simp only [mem_insert, mem_singleton, mem_layer] at hw ⊢
          rcases hw with rfl | rfl | rfl <;> assumption
        have hsum := sum_le_sum_of_subset (f := fun w => nbrAt G x w 3 - 1) hsub
        rw [sum_insert (by simp [hr12.symm, Ne.symm hnm.1]),
          sum_insert (by simp [Ne.symm hnm.2]), sum_singleton] at hsum
        unfold surplus at b4 ⊢
        change ∑ v ∈ layer G x 4, (nbrAt G x v 3 - 1) = 2 at b4
        change 3 ≤ ∑ v ∈ layer G x 4, (nbrAt G x v 3 - 1)
        omega
      omega
    -- Normalize folds `[e₁, e₂]` to `[(10, 12), (14, 16)]`.
    have hnf := normTwoFolds_ok e₁ he₁ e₂ he₂ hne_anc
    generalize normTwoFolds e₁.1 e₁.2 e₂.1 e₂.2 = code₁ at hnf
    let f₁ := f₀ ∘ fullAut code₁
    have hT₁ : IsTree G x f₁ := hT₀.comp (isAut_fullAut code₁)
    obtain ⟨rlist₁, hrmap₁, hrnd₁, hrv₁, hrall₁⟩ :=
      fold_transfer hT₀ (isAut_fullAut code₁) (src := [(10, 12), (14, 16)])
        (rlist := [(r₁, e₁), (r₂, e₂)])
        (by decide) (by simp [hr12.symm])
        (by intro t ht; simp at ht; rcases ht with rfl | rfl
            · exact ⟨dr₁, (hv_e e₁ he₁).1, (hv_e e₁ he₁).2.1, (hv_e e₁ he₁).2.2, a₁1, a₁2⟩
            · exact ⟨dr₂, (hv_e e₂ he₂).1, (hv_e e₂ he₂).2.1, (hv_e e₂ he₂).2.2, a₂1, a₂2⟩)
        (by simpa using hr_all₀) hnf (by decide) H.no4
    -- Extract the unique horizontal edge `(a', b')` in `f₁`.
    obtain ⟨u, v, du, dv, huv⟩ := exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
    obtain ⟨a₀, ha₀, ha₀', rfl⟩ := hT₁.cover₃ hc du
    obtain ⟨b₀, hb₀, hb₀', rfl⟩ := hT₁.cover₃ hc dv
    have hab₀ : a₀ ≠ b₀ := fun e => G.irrefl (e ▸ huv)
    obtain ⟨a', b', ha', hab', hb', ha'b'⟩ :
        ∃ a' b', 10 ≤ a' ∧ a' < b' ∧ b' < 22 ∧ G.Adj (f₁ a') (f₁ b') := by
      rcases lt_or_gt_of_ne hab₀ with hlt | hgt
      · exact ⟨a₀, b₀, ha₀, hlt, hb₀', huv⟩
      · exact ⟨b₀, a₀, hb₀, hgt, ha₀', huv.symm⟩
    have hhor_all₁ : ∀ c d, 10 ≤ c → c < d → d < 22 → G.Adj (f₁ c) (f₁ d) → (c, d) ∈ [(a', b')] := by
      intro c d hc1 hcd hd1 hcd_adj
      simp only [List.mem_singleton, Prod.mk.injEq]
      have h1' := eq_or_eq_of_horiz_le_two (by omega : horiz G x 3 ≤ 2)
        (hT₁.dists_three ha' (by omega)).1 (hT₁.dists_three (by omega) hb').1
        (hT₁.dists_three hc1 (by omega)).1 (hT₁.dists_three (by omega) hd1).1 ha'b' hcd_adj
      have h2' := eq_or_eq_of_horiz_le_two (by omega : horiz G x 3 ≤ 2)
        (hT₁.dists_three ha' (by omega)).1 (hT₁.dists_three (by omega) hb').1
        (hT₁.dists_three (by omega) hd1).1 (hT₁.dists_three hc1 (by omega)).1 ha'b' hcd_adj.symm
      rcases h1' with hc_eq | hc_eq <;> rcases h2' with hd_eq | hd_eq
      · have := hT₁.inj c (by omega) a' (by omega) hc_eq
        have := hT₁.inj d hd1 a' (by omega) hd_eq; omega
      · exact ⟨hT₁.inj c (by omega) a' (by omega) hc_eq, hT₁.inj d hd1 b' hb' hd_eq⟩
      · have := hT₁.inj c (by omega) b' hb' hc_eq
        have := hT₁.inj d hd1 a' (by omega) hd_eq; omega
      · have := hT₁.inj c (by omega) b' hb' hc_eq
        have := hT₁.inj d hd1 b' hb' hd_eq; omega
    -- Look up orbit in `orbits1h2f` preserving folds `[(10, 12), (14, 16)]`.
    have hl := lookup1h2f_ok a' (mem_parents_iff.mpr ⟨ha', by omega⟩)
      b' (mem_parents_iff.mpr ⟨by omega, hb'⟩) hab'
    rcases hres : lookup1h2f a' b' with ⟨code₂, rep⟩
    rw [hres] at hl
    obtain ⟨hrep_mem, hfold_map, hhor_map⟩ := hl
    let f := f₁ ∘ fullAut code₂
    have hT : IsTree G x f := hT₁.comp (isAut_fullAut code₂)
    have hrep_v : 10 ≤ rep.1 ∧ rep.1 < rep.2 ∧ rep.2 < 22 := by
      have hall_v : ∀ e ∈ orbits1h2f, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 := by decide
      exact hall_v rep hrep_mem
    have hmap_h : mapsEdgeSet (fullAut code₂) [rep] [(a', b')] = true := by
      simp [mapsEdgeSet, hhor_map]
    obtain ⟨hhor_adj, hhor_all⟩ := horiz_transfer hT₁ (isAut_fullAut code₂) hmap_h
      (by intro e he; simp at he; subst he; exact hrep_v)
      (by intro d hd; simp at hd; subst hd; exact ha'b') hhor_all₁
    obtain ⟨rlist₂, hrmap₂, hrnd₂, hrv₂, hrall₂⟩ :=
      fold_transfer hT₁ (isAut_fullAut code₂) (src := [(10, 12), (14, 16)]) (rlist := rlist₁)
        (by decide) hrnd₁
        (fun t ht => let h := hrv₁ t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
        hrall₁ (by simpa [hrmap₁] using hfold_map) (by decide) H.no4
    have hflen : rlist₂.length = 2 := by
      have := congrArg List.length hrmap₂; simpa using this
    have hfs_len : (freshSlots [] [rep] (rlist₂.map Prod.snd)).length = 18 := by
      rw [hrmap₂]
      have hcheck : ∀ e ∈ orbits1h2f, (freshSlots [] [e] [(10, 12), (14, 16)]).length = 18 := by decide
      exact hcheck rep hrep_mem
    obtain ⟨-, g, -, hErange, hE, hCl, hfar, hRim⟩ :=
      TreeChart.exists_labels hc hT (n := 42) (near := []) (hor := [rep]) (rlist := rlist₂)
        (fun l hl hl' => by simp [excessOf]; exact cub3 (by rw [(hT.dists_three hl hl').1]))
        (by simp) (by intro e he; simp at he; subst he; exact hrep_v) hhor_adj hhor_all
        hrnd₂ hrv₂ (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr') hrall₂ (by omega)
    rw [hrmap₂] at hErange hE hCl
    obtain ⟨ph, hph1, hph2, hgph, -⟩ := hRim h hxh
    obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hRim k hxk
    have hph_m : ph ∈ allRim 42 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
    have hpk_m : pk ∈ allRim 42 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
      (refuted_1h2f rep hrep_mem ph pk hph_m hpk_m)
  · -- **Subcase 2b: `h₃ = 4, b₄ = 0` (two horizontal edges, no folds).**
    have h4 : horiz G x 3 = 4 := by omega
    have b4 : surplus G x 4 = 0 := by omega
    -- Extract two distinct ordered horizontal edges in `f₀`.
    obtain ⟨u₁, v₁, du₁, dv₁, a₁⟩ := exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
    obtain ⟨a₁₀, ha₁₀, ha₁₀', rfl⟩ := hT₀.cover₃ hc du₁
    obtain ⟨b₁₀, hb₁₀, hb₁₀', rfl⟩ := hT₀.cover₃ hc dv₁
    have hab₁₀ : a₁₀ ≠ b₁₀ := fun e => G.irrefl (e ▸ a₁)
    obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, ha1⟩ :
        ∃ p₁ q₁, 10 ≤ p₁ ∧ p₁ < q₁ ∧ q₁ < 22 ∧ G.Adj (f₀ p₁) (f₀ q₁) := by
      rcases lt_or_gt_of_ne hab₁₀ with hlt | hgt
      · exact ⟨a₁₀, b₁₀, ha₁₀, hlt, hb₁₀', a₁⟩
      · exact ⟨b₁₀, a₁₀, hb₁₀, hgt, ha₁₀', a₁.symm⟩
    -- Normalize `(p₁, q₁)` to `e₁ ∈ [(10, 11), (10, 12), (10, 14)]`.
    have hn1 := normOneEdge_ok p₁ (mem_parents_iff.mpr ⟨hp₁, by omega⟩)
      q₁ (mem_parents_iff.mpr ⟨by omega, hq₁⟩) hpq₁
    rcases hres1 : normOneEdge p₁ q₁ with ⟨code₁, e₁⟩
    rw [hres1] at hn1
    obtain ⟨he₁_mem, he₁_map⟩ := hn1
    let f₁ := f₀ ∘ fullAut code₁
    have hT₁ : IsTree G x f₁ := hT₀.comp (isAut_fullAut code₁)
    have hae₁ : G.Adj (f₁ e₁.1) (f₁ e₁.2) := adj_of_normEdge he₁_map ha1
    have he₁_v : 10 ≤ e₁.1 ∧ e₁.1 < e₁.2 ∧ e₁.2 < 22 := by
      simp at he₁_mem; rcases he₁_mem with rfl | rfl | rfl <;> decide
    -- Find a second horizontal edge `(p₂, q₂) ≠ e₁` in `f₁`.
    have he₁_valid : ∀ e ∈ [e₁], 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f₁ e.1) (f₁ e.2) := by
      intro e he; simp at he; subst he; exact ⟨he₁_v.1, he₁_v.2.1, he₁_v.2.2, hae₁⟩
    obtain ⟨p₂, q₂, hp₂, hpq₂, hq₂, hne12', hae₂⟩ :=
      exists_new_horiz hc hT₁ (es := [e₁]) (by simp) he₁_valid (by simp; omega)
    have hne12 : (p₂, q₂) ≠ e₁ := by simpa using hne12'
    -- Every horizontal edge in `f₁` is either `e₁` or `(p₂, q₂)`.
    have hhor_all₁ : ∀ c d, 10 ≤ c → c < d → d < 22 → G.Adj (f₁ c) (f₁ d) →
        (c, d) ∈ [e₁, (p₂, q₂)] :=
      all_horiz_of_eq hc hT₁ (es := [e₁, (p₂, q₂)]) (by simp [hne12.symm])
        (by intro e he; simp at he; rcases he with rfl | rfl
            · exact ⟨he₁_v.1, he₁_v.2.1, he₁_v.2.2, hae₁⟩
            · exact ⟨hp₂, hpq₂, hq₂, hae₂⟩) (by simp; omega)
    -- Look up orbit in `orbits2h0f`.
    have hl := lookup2h0f_ok e₁ he₁_mem p₂ (mem_parents_iff.mpr ⟨hp₂, by omega⟩)
      q₂ (mem_parents_iff.mpr ⟨by omega, hq₂⟩) hpq₂ hne12
    rcases hres2 : lookup2h0f e₁.1 e₁.2 p₂ q₂ with ⟨code₂, rep⟩
    rw [hres2] at hl
    obtain ⟨hrep_mem, hhor_map⟩ := hl
    let f := f₁ ∘ fullAut code₂
    have hT : IsTree G x f := hT₁.comp (isAut_fullAut code₂)
    have hrep_v : (10 ≤ rep.1.1 ∧ rep.1.1 < rep.1.2 ∧ rep.1.2 < 22) ∧
        (10 ≤ rep.2.1 ∧ rep.2.1 < rep.2.2 ∧ rep.2.2 < 22) ∧ rep.1 ≠ rep.2 := by
      have hall_v : ∀ es ∈ orbits2h0f, (10 ≤ es.1.1 ∧ es.1.1 < es.1.2 ∧ es.1.2 < 22) ∧
          (10 ≤ es.2.1 ∧ es.2.1 < es.2.2 ∧ es.2.2 < 22) ∧ es.1 ≠ es.2 := by decide
      exact hall_v rep hrep_mem
    obtain ⟨hhor_adj, hhor_all⟩ := horiz_transfer hT₁ (isAut_fullAut code₂) hhor_map
      (by intro e he; simp at he; rcases he with rfl | rfl; exact hrep_v.1; exact hrep_v.2.1)
      (by intro d hd; simp at hd; rcases hd with rfl | rfl; exact hae₁; exact hae₂) hhor_all₁
    have hfs_len : (freshSlots [] [rep.1, rep.2] []).length = 20 := by
      have hcheck : ∀ es ∈ orbits2h0f, (freshSlots [] [es.1, es.2] []).length = 20 := by decide
      exact hcheck rep hrep_mem
    obtain ⟨-, g, -, hErange, hE, hCl, hfar, hRim⟩ :=
      TreeChart.exists_labels hc hT (n := 42) (near := []) (hor := [rep.1, rep.2]) (rlist := [])
        (fun l hl hl' => by simp [excessOf]; exact cub3 (by rw [(hT.dists_three hl hl').1]))
        (by simp [hrep_v.2.2])
        (by intro e he; simp at he; rcases he with rfl | rfl; exact hrep_v.1; exact hrep_v.2.1)
        hhor_adj hhor_all (by simp) (fun _ hm => by cases hm)
        (fun r' dr' => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr')
        (fun r' dr' hn2 => by
          have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr'; omega)
        (by simp only [List.map_nil, List.length_nil]; omega)
    obtain ⟨ph, hph1, hph2, hgph, -⟩ := hRim h hxh
    obtain ⟨pk, hpk1, hpk2, hgpk, -⟩ := hRim k hxk
    have hph_m : ph ∈ allRim 42 := List.mem_map.mpr ⟨ph - 22, List.mem_range.mpr (by omega), by omega⟩
    have hpk_m : pk ∈ allRim 42 := List.mem_map.mpr ⟨pk - 22, List.mem_range.mpr (by omega), by omega⟩
    exact H.false_of_chart_labels_init0 g hErange hE hCl hfar hph2 hpk2 hgph hgpk
      (refuted_2h0f rep hrep_mem ph pk hph_m hpk_m)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42
