import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeB3
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeTight
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Basic

/-!
# A single hub at order 40

**Theorem** (`SingleHub40.false_of_40`). Let `G` have diameter at most four, one vertex `h` of
degree greater than three and all other vertices cubic, with a vertex at distance four from `h`.
If `G` has no `C₄` and no `C₈`, its order is not `40`.

The proof proceeds in three non-circular stages from `SingleHubCore.Core.far_identity` (`n = 40`):
1. `no_a2`: no far vertex has `horiz₂ = 2` (forcing `0h0f` on the two `L2Chart` modes, refuted
   across all rim placements and hub degrees by `SingleHub40.CertsA2`).
2. `no_b3`: no far vertex has `surplus₃ = 1` (forcing `1h0f` or `0h2f` on `MergedChart`, normalized
   to `17` orbits via `SingleHub40.NormalizeB3` and refuted by `SingleHub40.CertsB3`).
3. Every far vertex is therefore tight (`SingleHubRim.FarTight`), so `horiz₃ + b₄ = 6` with
   `horiz₃` even and `b₄ ≤ 2`, leaving `2h2f` (`28` orbits) and `3h0f` (`160` orbits), normalized
   via `SingleHub40.NormalizeTight` and refuted across all branch-`3` rim hub placements and all hub
   degrees by `SingleHub40.CertsTight`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40

open SimpleGraph Finset RootedTree MixedHub43.Defs SingleHub40.Defs

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Shared helpers (reused by `SingleHub39`) -/

/-- Refute a chart with hub-independent initial state `init n E closed 0 0` for any closed-label
list (`l2cl`, `mcl`, or `cl`). -/
theorem false_of_chart_init0 {h : V} (C : SingleHubCore.Core G h) {n : ℕ}
    (hn : Fintype.card V = n) {closed : List ℕ} (g : ℕ → V) {E : List (ℕ × ℕ)}
    (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ closed, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ closed → 4 ≤ G.dist (g 0) (g i))
    {p : ℕ} (hp : p < n) (hgp : g p = h)
    (href : Completion.Refuted n [(p, G.degree h)] (Completion.init n E closed 0 0)) : False := by
  have h0 : 0 < n := by omega
  have hb := Completion.bijective_of_labelling g hErange hCl hfar h0 C.diam hn
  refine Completion.false_of_labelling g hErange hE hCl hfar h0 hn h0 h0
    G.irrefl (fun i hi => ?_) C.no4 C.no8 C.diam href
  rw [Completion.degOf_one]
  split_ifs with hip
  · rw [hip, hgp]
  · exact C.cubic _ fun e =>
      hip (congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨p, hp⟩) (e.trans hgp.symm)))

/-- Sublist preserves index order in a duplicate-free ambient list. -/
theorem sublist_idx_lt {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b : α} (hsub : [a, b].Sublist xs) : xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => cases hsub
  | cons z zs ih =>
    have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ h =>
      have ha : a ∈ zs := h.subset (by simp)
      have hb : b ∈ zs := h.subset (by simp)
      have haz : z ≠ a := fun e => hz (e ▸ ha)
      have hbz : z ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ hbz]
      exact Nat.succ_lt_succ (ih hnd' h)
    | cons_cons _ h =>
      have hb : b ∈ zs := h.subset (by simp)
      have hab : a ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      exact Nat.zero_lt_succ _

/-- A sublist whose elements all satisfy `p` is a sublist of `xs.filter p`. -/
theorem sublist_filter_of {α : Type*} {p : α → Bool} {l xs : List α}
    (hsub : l.Sublist xs) (hp : ∀ a ∈ l, p a = true) : l.Sublist (xs.filter p) := by
  induction hsub with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    rw [List.filter_cons]
    split_ifs
    · exact List.Sublist.cons a (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a List.mem_cons_self
    rw [List.filter_cons, ha]
    exact List.Sublist.cons_cons a (ih fun b hb => hp b (List.mem_cons_of_mem a hb))

/-- From a duplicate-free `3`-element list `hor` containing anchor `a` and contained in a
duplicate-free list `elig`, extract ordered indices `i < j < elig.length` of the other two elements
together with a permutation `hor.Perm [a, elig.getD i d, elig.getD j d]`. -/
theorem extract_two_other {hor elig : List (ℕ × ℕ)} {a d : ℕ × ℕ}
    (hnd : hor.Nodup) (hlen : hor.length = 3) (ha : a ∈ hor)
    (hsub : ∀ e ∈ hor, e ∈ elig) :
    ∃ i j, i < elig.length ∧ j < elig.length ∧ i < j ∧
      elig.getD i d ≠ a ∧ elig.getD j d ≠ a ∧
      hor.Perm [a, elig.getD i d, elig.getD j d] := by
  have hperm : (a :: hor.erase a).Perm hor := (List.perm_cons_erase ha).symm
  have helen : (hor.erase a).length = 2 := by
    rw [List.length_erase_of_mem ha]; omega
  rcases hrest : hor.erase a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [hrest] at helen
  · simp [hrest] at helen
  · rw [hrest] at hperm
    have hnd3 : ([a, x, y] : List (ℕ × ℕ)).Nodup := (hperm.nodup_iff).mpr hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd3
    obtain ⟨⟨hax, hay⟩, hxy⟩ := hnd3
    have hx : x ∈ elig := hsub x (hperm.mem_iff.mp (by simp))
    have hy : y ∈ elig := hsub y (hperm.mem_iff.mp (by simp))
    let ix := elig.idxOf x
    let iy := elig.idxOf y
    have hix : ix < elig.length := List.idxOf_lt_length_of_mem hx
    have hiy : iy < elig.length := List.idxOf_lt_length_of_mem hy
    have hgx : elig.getD ix d = x := by
      simp [ix, List.getD_eq_getElem?_getD, List.getElem?_idxOf hx]
    have hgy : elig.getD iy d = y := by
      simp [iy, List.getD_eq_getElem?_getD, List.getElem?_idxOf hy]
    have hne : ix ≠ iy := fun e => hxy (hgx.symm.trans ((congrArg (elig.getD · d) e).trans hgy))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨ix, iy, hix, hiy, hlt, hgx ▸ Ne.symm hax, hgy ▸ Ne.symm hay,
        hgx.symm ▸ hgy.symm ▸ hperm.symm⟩
    · exact ⟨iy, ix, hiy, hix, hgt, hgy ▸ Ne.symm hay, hgx ▸ Ne.symm hax,
        hgy.symm ▸ hgx.symm ▸ hperm.symm.trans (List.Perm.cons a (List.Perm.swap y x []))⟩
  · simp [hrest] at helen

/-- In a tight far-root tree, no layer-three horizontal edge has both endpoints in branch `1` or
both in branch `2`. -/
theorem not_adj_far_branch_of_tight {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : SingleHubFar.FarTree G h x f) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hij : anc i = anc j) (hA : anc i ≠ 3) : ¬G.Adj (f i) (f j) := by
  obtain ⟨-, h2, -, -⟩ := tight (hF.far_anc hi hi' hA)
  have di := hF.tree.dist_anc C.conn hi hi'
  have dj := hF.tree.dist_anc C.conn hj hj'
  rw [← hij] at dj
  exact not_adj_of_horiz_eq_zero h2 di dj

/-- In a far-root tree, the hub `h` cannot be adjacent to any layer-three vertex in branch `1`
or branch `2`. -/
theorem not_adj_hub_far {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : SingleHubFar.FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hA : anc l ≠ 3) :
    ¬G.Adj (f l) h := by
  intro hlh
  have e := hF.far_anc hl hl' hA
  have t := dist_le_dist_add C.conn (f (anc l)) (f l) h
  rw [hF.tree.dist_anc C.conn hl hl', SimpleGraph.dist_eq_one_iff_adj.mpr hlh,
    SimpleGraph.dist_comm] at t
  omega

/-- Every far-root tree has a branch-`3` layer-three neighbour of the hub `h`. -/
theorem hub_branch_three {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : SingleHubFar.FarTree G h x f) :
    ∃ l, 10 ≤ l ∧ l < 22 ∧ anc l = 3 ∧ G.Adj (f l) h := by
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨q, hqh, hq⟩ := exists_parent C.conn x (v := h) (by omega)
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ C.conn (by omega : G.dist x q = 3)
  have hl3 : anc l = 3 := by
    by_contra hA; exact not_adj_hub_far C hF hl hl' hA hqh
  exact ⟨l, hl, hl', hl3, hqh⟩

theorem mem_branchRim_of {n : ℕ} {hor folds : List (ℕ × ℕ)} {p : ℕ}
    (hp1 : 22 ≤ p) (hp2 : p < n) (hbr : TreeChart.rimBranch [] hor folds p = 3) :
    p ∈ TreeChart.branchRim n [] hor folds 3 := by
  simp only [TreeChart.branchRim, TreeChart.allRim, List.mem_filter, List.mem_map,
    List.mem_range, decide_eq_true_eq]
  exact ⟨⟨p - 22, by omega, by omega⟩, hbr⟩

theorem mapsEdgeSet_singleton {σ : ℕ → ℕ} {e d : ℕ × ℕ} (h : normEdge σ e = d) :
    mapsEdgeSet σ [e] [d] = true := by
  simp [mapsEdgeSet, h]

theorem fullAut_anc_three : ∀ c ∈ List.range 1024, ∀ u ∈ TreeChart.parents,
    anc (TreeChart.fullAut c u) = 3 ↔ anc u = 3 := by decide +kernel

theorem fullAut_stab1f_1820 : ∀ c ∈ List.range 1024,
    normEdge (TreeChart.fullAut c) (18, 20) = (18, 20) →
    ∀ u ∈ TreeChart.parents,
      (TreeChart.fullAut c u = 18 ∨ TreeChart.fullAut c u = 20) ↔ (u = 18 ∨ u = 20) := by
  decide +kernel

/-- Every eligible layer-three edge of a tight far-root tree belongs to `eligHorTree`. -/
theorem mem_eligHorTree_of_tight {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : SingleHubFar.FarTree G h x f)
    {e : ℕ × ℕ} (h1 : 10 ≤ e.1) (h2 : e.1 < e.2) (h3 : e.2 < 22)
    (hadj : G.Adj (f e.1) (f e.2)) : e ∈ eligHorTree := by
  rcases e with ⟨a, b⟩
  refine mem_eligHorTree_iff.mpr ⟨h1, h2, h3, ?_⟩
  by_cases ha : anc a = anc b
  · by_cases hC : anc a = 3
    · exact Or.inr hC
    · exact absurd hadj (not_adj_far_branch_of_tight C tight hF h1 (by omega) (by omega) h3 ha hC)
  · exact Or.inl ha

/-- Refute a tight far-root tree once its horizontal edges and folds match a certified chart. -/
theorem false_of_tree_chart {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h) {n : ℕ}
    (hn : Fintype.card V = n) (hF : SingleHubFar.FarTree G h x f)
    {hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hhor_nd : hor.Nodup)
    (hhor_v : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hn' : 22 + rlist.length + (TreeChart.freshSlots [] hor (rlist.map Prod.snd)).length = n)
    (href : ∀ p D, p ∈ TreeChart.branchRim n [] hor (rlist.map Prod.snd) 3 →
      Completion.Refuted n [(p, D)]
        (Completion.init n (TreeChart.E [] hor (rlist.map Prod.snd)) cl 0 0)) : False := by
  have hdeg : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
    simp only [TreeChart.excessOf]
    exact C.cubic (f l) (C.ne_of_far hF.far (by rw [(hF.tree.dists_three hl hl').1]))
  obtain ⟨-, g, -, hEr, hE, hCl, hfar, hsurj⟩ :=
    TreeChart.exists_labels C.conn hF.tree hdeg hhor_nd hhor_v hhor_adj hhor_all hr_nd hr_v
      (fun r dr => TreeChart.nbrAt_le_two_of_tree C.conn hF.tree C.no4 C.no8 dr) hr_all hn'
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨l, hl, hl', hl3, hlh⟩ := hub_branch_three C hF
  obtain ⟨p, hp1, hp2, hgp, hbr⟩ := hsurj h hxh
  have hp_mem : p ∈ TreeChart.branchRim n [] hor (rlist.map Prod.snd) 3 :=
    mem_branchRim_of hp1 hp2 ((hbr l hl hl' hlh).trans hl3)
  exact C.false_of_chart_labels_init0 hn g hEr hE hCl hfar hp2 hgp (href p (G.degree h) hp_mem)

/-! ### Stage 1 (`n = 40`): no far vertex has `horiz₂ = 2` -/

private theorem no_a2 {h x : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 40)
    (hx : G.dist h x = 4) : horiz G x 2 = 0 := by
  have hid := C.far_identity hx
  have hne1 := horiz_ne_one (G := G) x 1
  have hne2 := horiz_ne_one (G := G) x 2
  by_contra h2ne
  have h2 : horiz G x 2 = 2 := by omega
  have h1 : horiz G x 1 = 0 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have b4 : surplus G x 4 = 0 := by omega
  obtain ⟨m, f, hL⟩ := L2Chart.exists_l2tree C.conn
    (fun hv => C.cubic _ (C.ne_of_far hx (by omega))) h1 h2 b2 b3
  obtain ⟨rlist, -, -, hrlen, -, hrall⟩ := L2Chart.fold_extract_l2tree C.conn hL C.no4 C.no8
  have hrnil : rlist = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hrnil
  have hdeg : ∀ l, 10 ≤ l → l < 20 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
    simp only [TreeChart.excessOf]
    exact C.cubic (f l) (C.ne_of_far hx (by rw [hL.dist_three hl hl']))
  have hhor_all : ∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f a) (f b) → (a, b) ∈ ([] : List (ℕ × ℕ)) :=
    fun a b ha hab hb hadj =>
      (not_adj_of_horiz_eq_zero h3 (hL.dist_three ha (by omega)) (hL.dist_three (by omega) hb) hadj).elim
  have hslot : 20 + ([] : List (V × ℕ × ℕ)).length + (L2Chart.freshSlots [] [] []).length = 40 := by
    simp only [List.length_nil]; decide
  obtain ⟨g, -, hEr, hE, hCl, hfar, hsurj, -⟩ :=
    L2Chart.exists_labels C.conn hL (near := []) (hor := []) (rlist := []) hdeg List.nodup_nil
      (fun _ h => nomatch h) (fun _ h => nomatch h) hhor_all List.nodup_nil (fun _ h => nomatch h)
      (fun r dr => L2Chart.nbrAt_le_two_of_l2tree C.conn hL C.no4 C.no8 dr) hrall hslot
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
  obtain ⟨p, hp1, hp2, hgp, -⟩ := hsurj h hxh
  exact false_of_chart_init0 C hn g hEr hE hCl hfar hp2 hgp
    (CertsA2.refuted_a2 m p (G.degree h) (mem_s40RimL2_iff.mpr ⟨hp1, hp2⟩))

/-! ### Stage 2 (`n = 40`): no far vertex has `surplus₃ = 1` -/

private theorem orbitsB3_spec : ∀ o ∈ CertsB3.orbitsB3,
    o.1.Nodup ∧ (∀ e ∈ o.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    o.2.Nodup ∧ (∀ e ∈ o.2, 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    21 + o.2.length + (MergedChart.freshSlots [] o.1 o.2).length = 40 := by decide +kernel

private theorem false_of_mtree_orbit {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hn : Fintype.card V = 40) (hx : G.dist h x = 4) (hM : MergedTree.IsMTree G x f)
    {o : List (ℕ × ℕ) × List (ℕ × ℕ)} (ho : o ∈ CertsB3.orbitsB3)
    (hhor_adj : ∀ e ∈ o.1, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ o.1)
    {rlist : List (V × ℕ × ℕ)} (hrsnd : rlist.map Prod.snd = o.2)
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) : False := by
  obtain ⟨h1nd, h1v, -, -, hslot⟩ := orbitsB3_spec o ho
  have hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
    simp only [TreeChart.excessOf]
    exact C.cubic (f l) (C.ne_of_far hx (by rw [hM.dist_three hl hl']))
  have hslot' : 21 + rlist.length + (MergedChart.freshSlots [] o.1 (rlist.map Prod.snd)).length = 40 := by
    have hlen : rlist.length = o.2.length := by rw [← hrsnd, List.length_map]
    rw [hrsnd, hlen]; exact hslot
  obtain ⟨g, -, hEr, hE, hCl, hfar, hsurj, -⟩ :=
    MergedChart.exists_labels C.conn hM hdeg h1nd h1v hhor_adj hhor_all hr_nd hr_v
      (fun r dr => MixedHub43.nbrAt_le_two_of_mtree C.conn hM C.no4 C.no8 dr) hslot'
  rw [hrsnd] at hEr hE hCl
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
  obtain ⟨p, hp1, hp2, hgp⟩ := hsurj h hxh
  exact false_of_chart_init0 C hn g hEr hE hCl hfar hp2 hgp
    (CertsB3.refuted_b3 o ho p (G.degree h) (mem_s40RimM_iff.mpr ⟨hp1, hp2⟩))

private theorem no_b3 {h x : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 40)
    (hx : G.dist h x = 4) : surplus G x 3 = 0 := by
  have hid := C.far_identity hx
  have hne1 := horiz_ne_one (G := G) x 1
  have h2 := no_a2 C hn hx
  by_contra hb3ne
  have b3 : surplus G x 3 = 1 := by omega
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  obtain ⟨f, hM⟩ := MergedTree.exists_mtree C.conn
    (fun hv => C.cubic _ (C.ne_of_far hx (by omega))) h1 h2 b2 C.no4 b3
  obtain ⟨hor, _, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := MixedHub43.horiz_extract_mtree C.conn hM
  obtain ⟨rlist, hr_sub, hr_nd, hr_len, hr_v, _⟩ :=
    MixedHub43.fold_extract_mtree C.conn hM C.no4 C.no8
  have hsum : 2 * hor.length + rlist.length = 2 := by omega
  rcases hhor_eq : hor with _ | ⟨⟨a, b⟩, _ | _⟩
  · -- `0h2f`: no horizontal edges, two folds
    have hrl2 : rlist.length = 2 := by simp [hhor_eq] at hsum; omega
    rcases hr_eq : rlist with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
    · simp [hr_eq] at hrl2
    · simp [hr_eq] at hrl2
    · rw [hr_eq] at hr_sub hr_nd hr_v
      have hsub2 : [t₁.2, t₂.2].Sublist validMFolds := by simpa using hr_sub
      have ht1m : t₁.2 ∈ validMFolds := hsub2.subset (by simp)
      have ht2m : t₂.2 ∈ validMFolds := hsub2.subset (by simp)
      let i := validMFolds.idxOf t₁.2
      let j := validMFolds.idxOf t₂.2
      have hi : i < 8 := List.idxOf_lt_length_of_mem ht1m
      have hj : j < 8 := List.idxOf_lt_length_of_mem ht2m
      have hij : i < j := sublist_idx_lt MixedHub43.validMFolds_nodup hsub2
      have hgi : validMFolds.getD i (11, 12) = t₁.2 := by
        simp [i, List.getD_eq_getElem?_getD, List.getElem?_idxOf ht1m]
      have hgj : validMFolds.getD j (11, 12) = t₂.2 := by
        simp [j, List.getD_eq_getElem?_getD, List.getElem?_idxOf ht2m]
      have hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
        simp only [TreeChart.excessOf]
        exact C.cubic (f l) (C.ne_of_far hx (by rw [hM.dist_three hl hl']))
      have hfeas : mIsFeas [] [] [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12)] = true := by
        rw [hgi, hgj]
        exact MixedHub43.mIsFeas_of_mtree hM hdeg List.nodup_nil (fun _ h => nomatch h) hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
      have hok := NormalizeB3.lookupB3_2f_ok i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) hij hfeas
      rcases hres : NormalizeB3.lookupB3_2f i j with ⟨code, rep⟩
      rw [hres, hgi, hgj] at hok
      obtain ⟨hrep, hmap⟩ := hok
      obtain ⟨-, -, hrep_nd, hrep_v, -⟩ := orbitsB3_spec ([], rep) hrep
      have hσ := isMAut_mAut code
      have hM' := SingleHubHex41.isMTree_comp hM hσ
      have hhor_all' : ∀ u v, 10 ≤ u → u < v → v < 21 → G.Adj ((f ∘ mAut code) u) ((f ∘ mAut code) v) →
          (u, v) ∈ ([] : List (ℕ × ℕ)) :=
        (MixedHub43.mhoriz_transfer hM hσ (src := []) (dst := []) (by simp [mapsEdgeSet])
          (fun _ h => nomatch h) (fun _ h => nomatch h) (hhor_eq ▸ hhor_all)).2
      obtain ⟨rlist', hsnd', hnd', hv'⟩ := MixedHub43.mfold_transfer hM hσ hrep_v hr_nd
        (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
        hmap hrep_nd
      exact false_of_mtree_orbit C hn hx hM' hrep (fun _ h => nomatch h) hhor_all' hsnd' hnd' hv'
    · simp [hr_eq] at hrl2
  · -- `1h0f`: one horizontal edge `(a, b)`, zero folds
    have hrnil : rlist = [] := by rw [hhor_eq] at hsum; simpa using hsum
    subst hrnil
    rw [hhor_eq] at hhor_v hhor_all
    obtain ⟨ha1, hab, hb2, hadj⟩ := hhor_v (a, b) List.mem_cons_self
    have hok := NormalizeB3.lookupB3_1h_ok a (MergedChart.mem_mparents_iff.mpr ⟨ha1, by omega⟩)
      b (MergedChart.mem_mparents_iff.mpr ⟨by omega, hb2⟩) hab
    rcases hres : NormalizeB3.lookupB3_1h a b with ⟨code, rep⟩
    rw [hres] at hok
    obtain ⟨hrep, hnorm⟩ := hok
    obtain ⟨-, hrep_v, -, -, -⟩ := orbitsB3_spec ([rep], []) hrep
    have hσ := isMAut_mAut code
    have hM' := SingleHubHex41.isMTree_comp hM hσ
    have ⟨hadj', hall'⟩ := MixedHub43.mhoriz_transfer hM hσ (mapsEdgeSet_singleton hnorm) hrep_v
      (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rw [hd]; exact hadj)
      hhor_all
    exact false_of_mtree_orbit C hn hx hM' hrep hadj' hall' (rlist := []) rfl List.nodup_nil
      (fun _ h => nomatch h)
  · rw [hhor_eq] at hsum; simp at hsum; omega

/-! ### Stage 3 (`n = 40`): tight far root (`2h2f` and `3h0f`) -/

private theorem orbitsT2h2f_spec : ∀ hor ∈ CertsTight.orbitsT2h2f,
    hor.Nodup ∧ (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    22 + 2 + (TreeChart.freshSlots [] hor [(18, 20), (18, 21)]).length = 40 := by decide +kernel

private theorem orbitsT3h0f_spec : ∀ hor ∈ CertsTight.orbitsT3h0f,
    hor.Nodup ∧ (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    22 + 0 + (TreeChart.freshSlots [] hor []).length = 40 := by decide +kernel

private theorem false_of_2h2f {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hn : Fintype.card V = 40)
    (hF : SingleHubFar.FarTree G h x f) (h4 : horiz G x 3 = 4) (hb4 : surplus G x 4 = 2) : False := by
  -- Extract the two folds and normalize them to `(18, 20)` and `(18, 21)`.
  obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  obtain ⟨r₂, h21, dr₂, n₂⟩ := exists_second (G := G) (y := x) (r₁ := r₁) (i := 3) (j := 4)
    rfl dr₁ (SingleHubRim.nbrAt_le_two_of_fold C tight hF dr₁) (by omega)
  have h12 : r₁ ≠ r₂ := h21.symm
  obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt n₁
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hF.tree.cover₃ C.conn dp₁
  obtain ⟨j₁, hj₁, hj₁', rfl⟩ := hF.tree.cover₃ C.conn dp₂
  have hij₁ : i₁ ≠ j₁ := fun e => hp (congrArg f e)
  have hf1 := SingleHubRim.fold_labels_of_tight C tight hF dr₁ hi₁ hi₁' hj₁ hj₁' hij₁ a₁ a₂
  obtain ⟨σ₁, hσ₁, h1s, h2s, hm₁⟩ :=
    SingleHub44.normalize_Cn i₁ j₁ hi₁' hi₁ hj₁' hj₁ hij₁ hf1.1 hf1.2.1 hf1.2.2
  let f₁ := f ∘ σ₁
  have hF₁ : SingleHubFar.FarTree G h x f₁ := SingleHub44.farTree_comp hF hσ₁ h1s h2s
  have ar₁ : G.Adj r₁ (f₁ 18) ∧ G.Adj r₁ (f₁ 20) := by
    rcases hm₁ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r₁ (f (σ₁ 18)); rw [e1]; exact a₁,
             by change G.Adj r₁ (f (σ₁ 20)); rw [e2]; exact a₂⟩
    · exact ⟨by change G.Adj r₁ (f (σ₁ 18)); rw [e1]; exact a₂,
             by change G.Adj r₁ (f (σ₁ 20)); rw [e2]; exact a₁⟩
  have hnorm2 : ∃ f₂, SingleHubFar.FarTree G h x f₂ ∧
      G.Adj r₁ (f₂ 18) ∧ G.Adj r₁ (f₂ 20) ∧ G.Adj r₂ (f₂ 18) ∧ G.Adj r₂ (f₂ 21) := by
    rcases SingleHubRim.fold_parents C tight hF₁ dr₁ dr₂ h12 ar₁.1 ar₁.2 n₂ with b | b | b
    · exact (SingleHubRim.false_of_shared_fold C hF₁ h12 (i := 18) (j := 20)
        (by decide) (by decide) (by decide) ar₁.1 ar₁.2 b.1 b.2).elim
    · exact ⟨f₁, hF₁, ar₁.1, ar₁.2, b.1, b.2⟩
    · refine ⟨f₁ ∘ TreeChart.swapSub 2,
        SingleHub44.farTree_comp hF₁ (TreeChart.isAut_swapSub 2 (by decide)) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
      · change G.Adj r₁ (f₁ (TreeChart.swapSub 2 18)); rw [show TreeChart.swapSub 2 18 = 20 by decide]; exact ar₁.2
      · change G.Adj r₁ (f₁ (TreeChart.swapSub 2 20)); rw [show TreeChart.swapSub 2 20 = 18 by decide]; exact ar₁.1
      · change G.Adj r₂ (f₁ (TreeChart.swapSub 2 18)); rw [show TreeChart.swapSub 2 18 = 20 by decide]; exact b.2
      · change G.Adj r₂ (f₁ (TreeChart.swapSub 2 21)); rw [show TreeChart.swapSub 2 21 = 19 by decide]; exact b.1
  obtain ⟨f₂, hF₂, r118, r120, r218, r221⟩ := hnorm2
  let rlist₂ : List (V × ℕ × ℕ) := [(r₁, (18, 20)), (r₂, (18, 21))]
  have hr_nd₂ : (rlist₂.map Prod.fst).Nodup := by simp [rlist₂, h12]
  have hr_v₂ : ∀ t ∈ rlist₂, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      G.Adj t.1 (f₂ t.2.1) ∧ G.Adj t.1 (f₂ t.2.2) := by
    intro t ht; simp only [rlist₂, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · dsimp only; exact ⟨dr₁, by decide, by decide, by decide, r118, r120⟩
    · dsimp only; exact ⟨dr₂, by decide, by decide, by decide, r218, r221⟩
  have hr_all₂ : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist₂.map Prod.fst := by
    intro r dr nr
    simp only [rlist₂, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    by_contra hne; rw [not_or] at hne
    exact SingleHubRim.false_of_three_folds C tight hF₂ dr₁ dr₂ dr h12 (Ne.symm hne.1)
      (Ne.symm hne.2) n₁ n₂ nr
  -- Extract the two horizontal edges and verify feasibility (which forces both to avoid 18).
  obtain ⟨hor, _, hhor_nd, hhor_len, hhor_v, hhor_all⟩ :=
    MixedHub43.horiz_extract_tree C.conn hF₂.tree
  have hhl2 : hor.length = 2 := by omega
  rcases hhor_eq : hor with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩
  · simp [hhor_eq] at hhl2
  · simp [hhor_eq] at hhl2
  · rw [hhor_eq] at hhor_nd hhor_v hhor_all
    have hdeg₂ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₂ l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
      simp only [TreeChart.excessOf]
      exact C.cubic (f₂ l) (C.ne_of_far hF₂.far (by rw [(hF₂.tree.dists_three hl hl').1]))
    have hfeas₂ : isFeas [] [e₁, e₂] [(18, 20), (18, 21)] = true :=
      MixedHub43.isFeas_of_tree hF₂.tree hdeg₂ hhor_nd hhor_v hr_nd₂ hr_v₂
    have hno18 : ∀ e ∈ [e₁, e₂], e ∈ eligHorNo18 := by
      intro e he
      have hv := hhor_v e he
      have hel := mem_eligHorTree_of_tight C tight hF₂ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      have h18cap : TreeChart.pairDeg [e₁, e₂] 18 + TreeChart.pairDeg [(18, 20), (18, 21)] 18 ≤ 2 := by
        have h := List.all_eq_true.mp hfeas₂ 18 (by decide)
        simpa [TreeChart.excessOf] using h
      have hpd0 : TreeChart.pairDeg [e₁, e₂] 18 = 0 := by
        have : TreeChart.pairDeg [(18, 20), (18, 21)] 18 = 2 := by decide
        omega
      have hne18 : e.1 ≠ 18 ∧ e.2 ≠ 18 := by
        by_contra hc
        have hmemf : e ∈ [e₁, e₂].filter (fun d => decide (d.1 = 18 ∨ d.2 = 18)) := by
          simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨he, by tauto⟩
        have hpos : 0 < ([e₁, e₂].filter (fun d => decide (d.1 = 18 ∨ d.2 = 18))).length :=
          List.length_pos_of_mem hmemf
        have hpd : TreeChart.pairDeg [e₁, e₂] 18 =
            ([e₁, e₂].filter (fun d => decide (d.1 = 18 ∨ d.2 = 18))).length := rfl
        omega
      rcases e with ⟨a, b⟩
      exact mem_eligHorNo18_iff.mpr ⟨hel, hne18.1, hne18.2⟩
    have he1m : e₁ ∈ eligHorNo18 := hno18 e₁ (by simp)
    have he2m : e₂ ∈ eligHorNo18 := hno18 e₂ (by simp)
    have hne12 : e₁ ≠ e₂ := by simp only [List.nodup_cons, List.mem_singleton] at hhor_nd; exact hhor_nd.1
    let i := eligHorNo18.idxOf e₁
    let j := eligHorNo18.idxOf e₂
    have hi : i < 43 := List.idxOf_lt_length_of_mem he1m
    have hj : j < 43 := List.idxOf_lt_length_of_mem he2m
    have hgi : eligHorNo18.getD i (10, 14) = e₁ := by
      simp [i, List.getD_eq_getElem?_getD, List.getElem?_idxOf he1m]
    have hgj : eligHorNo18.getD j (10, 14) = e₂ := by
      simp [j, List.getD_eq_getElem?_getD, List.getElem?_idxOf he2m]
    have hijn : i ≠ j := fun e => hne12 (hgi.symm.trans ((congrArg (eligHorNo18.getD · (10, 14)) e).trans hgj))
    -- Order `(i, j)` ascending and look up the certified orbit.
    have hdispatch : ∀ p q : ℕ, p < 43 → q < 43 → p < q →
        (∀ e, e ∈ [eligHorNo18.getD p (10, 14), eligHorNo18.getD q (10, 14)] ↔ e ∈ [e₁, e₂]) →
        False := by
      intro p q hp hq hpq hiff
      have hnd_pq : ([eligHorNo18.getD p (10, 14), eligHorNo18.getD q (10, 14)] : List (ℕ × ℕ)).Nodup := by
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro heq
        have hp' : p < eligHorNo18.length := hp
        have hq' : q < eligHorNo18.length := hq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp',
          List.getElem?_eq_getElem hq', Option.getD_some] at heq
        have hpq_eq : p = q := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp eligHorNo18_nodup)
          (a₁ := ⟨p, hp'⟩) (a₂ := ⟨q, hq'⟩) heq)
        omega
      have hfeas_pq : isFeas [] [eligHorNo18.getD p (10, 14), eligHorNo18.getD q (10, 14)]
          [(18, 20), (18, 21)] = true :=
        MixedHub43.isFeas_of_tree hF₂.tree hdeg₂ hnd_pq (fun e he => hhor_v e ((hiff e).mp he)) hr_nd₂ hr_v₂
      have hok := NormalizeTight.lookup2h2f_ok hp hq hpq hfeas_pq
      rcases hres : NormalizeTight.lookup2h2f p q with ⟨code, rep⟩
      rw [hres] at hok
      obtain ⟨hcode, hfmap, hrep, hmap⟩ := hok
      obtain ⟨hrep_nd, hrep_v, hslot⟩ := orbitsT2h2f_spec rep hrep
      have hσ := TreeChart.isAut_fullAut code
      have hF₃ := SingleHub44.farTree_comp_ac hF₂ hσ (TreeChart.fullAut_fix_three hcode).2
      have ⟨hadj₃, hall₃⟩ := MixedHub43.horiz_transfer hF₂.tree hσ hmap hrep_v
        (fun d hd => (hhor_v d ((hiff d).mp hd)).2.2.2)
        (fun a b ha hab hb hadj => (hiff (a, b)).mpr (hhor_all a b ha hab hb hadj))
      obtain ⟨rlist₃, hsnd₃, hr_nd₃, hr_v₃, hr_all₃⟩ := MixedHub43.fold_transfer hF₂.tree hσ
        (src := [(18, 20), (18, 21)]) (by decide) hr_nd₂ hr_v₂ hr_all₂ hfmap (by decide) C.no4
      have hslot₃ : 22 + rlist₃.length + (TreeChart.freshSlots [] rep (rlist₃.map Prod.snd)).length = 40 := by
        have hlen : rlist₃.length = 2 := by
          have := congrArg List.length hsnd₃; simpa using this
        rw [hsnd₃, hlen]; exact hslot
      exact false_of_tree_chart C hn hF₃ hrep_nd hrep_v hadj₃ hall₃ hr_nd₃ hr_v₃ hr_all₃ hslot₃
        (fun hub D hhub => by rw [hsnd₃] at hhub ⊢; exact CertsTight.refuted_t2h2f rep hrep hub D hhub)
    rcases lt_or_gt_of_ne hijn with hlt | hgt
    · exact hdispatch i j hi hj hlt (fun e => by rw [hgi, hgj])
    · exact hdispatch j i hj hi hgt (fun e => by rw [hgi, hgj]; simp [or_comm])
  · simp [hhor_eq] at hhl2

private theorem false_of_3h0f_lookup {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hn : Fintype.card V = 40) (hF : SingleHubFar.FarTree G h x f) (hb4 : surplus G x 4 = 0)
    {hor : List (ℕ × ℕ)} (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    {code : ℕ} {rep : List (ℕ × ℕ)} (hcode : code < 1024) (hrep : rep ∈ CertsTight.orbitsT3h0f)
    (hmap : mapsEdgeSet (TreeChart.fullAut code) rep hor = true) : False := by
  obtain ⟨hrep_nd, hrep_v, hslot⟩ := orbitsT3h0f_spec rep hrep
  have hσ := TreeChart.isAut_fullAut code
  have hF' := SingleHub44.farTree_comp_ac hF hσ (TreeChart.fullAut_fix_three hcode).2
  have ⟨hadj', hall'⟩ := MixedHub43.horiz_transfer hF.tree hσ hmap hrep_v hhor_adj hhor_all
  obtain ⟨rlist, -, -, hrlen, -, hrall⟩ :=
    MixedHub43.fold_extract_tree C.conn hF'.tree C.no4 C.no8
  have hrnil : rlist = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hrnil
  exact false_of_tree_chart C hn hF' (rlist := []) hrep_nd hrep_v hadj' hall' List.nodup_nil
    (fun _ h => nomatch h) hrall hslot
    (fun hub D hhub => CertsTight.refuted_t3h0f rep hrep hub D hhub)

private theorem false_of_3h0f {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hn : Fintype.card V = 40)
    (hF : SingleHubFar.FarTree G h x f) (h6 : horiz G x 3 = 6) (hb4 : surplus G x 4 = 0) : False := by
  obtain ⟨hor, hhor_sub, hhor_nd, hhor_len, hhor_v, hhor_all⟩ :=
    MixedHub43.horiz_extract_tree C.conn hF.tree
  have helig : ∀ e ∈ hor, e ∈ eligHorTree := fun e he =>
    let hv := hhor_v e he; mem_eligHorTree_of_tight C tight hF hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  -- Case 1: at least one AB horizontal edge (`anc e.1 ≠ 3 ∧ anc e.2 ≠ 3`).
  by_cases hAB : ∃ e ∈ hor, anc e.1 ≠ 3 ∧ anc e.2 ≠ 3
  · obtain ⟨e₀, he₀, ha1, ha2⟩ := hAB
    obtain ⟨hnc, hne⟩ := NormalizeTight.normAB_ok e₀ (helig e₀ he₀) ha1 ha2
    let f' := f ∘ TreeChart.fullAut (NormalizeTight.normAB e₀.1 e₀.2)
    have hF' := SingleHub44.farTree_comp_ac hF (TreeChart.isAut_fullAut _)
      (TreeChart.fullAut_fix_three hnc).2
    have h1014 : G.Adj (f' 10) (f' 14) := MixedHub43.adj_of_normEdge hne (hhor_v e₀ he₀).2.2.2
    obtain ⟨hor', _, hnd', hlen', hv', hall'⟩ := MixedHub43.horiz_extract_tree C.conn hF'.tree
    have hmem1014 : (10, 14) ∈ hor' := hall' 10 14 (by decide) (by decide) (by decide) h1014
    have helig' : ∀ e ∈ hor', e ∈ eligHorTree := fun e he =>
      let hv := hv' e he; mem_eligHorTree_of_tight C tight hF' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    obtain ⟨i, j, hi, hj, hij, h1ne, h2ne, hperm⟩ :=
      extract_two_other (d := (10, 14)) hnd' (by omega) hmem1014 helig'
    have hdeg' : ∀ l, 10 ≤ l → l < 22 → G.degree (f' l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
      simp only [TreeChart.excessOf]
      exact C.cubic (f' l) (C.ne_of_far hF'.far (by rw [(hF'.tree.dists_three hl hl').1]))
    have hfeas : isFeas [] [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] [] = true :=
      MixedHub43.isFeas_of_tree hF'.tree hdeg' (hperm.nodup_iff.mp hnd')
        (fun e he => hv' e (hperm.mem_iff.mpr he)) (rlist := []) List.nodup_nil (fun _ h => nomatch h)
    have hok := NormalizeTight.lookup3h0f_AB_ok hi hj hij h1ne h2ne hfeas
    rcases hres : NormalizeTight.lookup3h0f_AB i j with ⟨code, rep⟩
    rw [hres] at hok
    exact false_of_3h0f_lookup C hn hF' hb4
      (fun e he => (hv' e (hperm.mem_iff.mpr he)).2.2.2)
      (fun a b ha hab hb hadj => hperm.mem_iff.mp (hall' a b ha hab hb hadj))
      hok.1 hok.2.1 hok.2.2
  -- Case 2: no AB edge; at least one AC/BC edge (`anc e.1 ≠ 3 ∧ anc e.2 = 3`).
  · have hnoAB : ∀ e ∈ hor, e ∈ eligHorNoAB := by
      intro e he
      have hel := helig e he
      have hne : ¬(anc e.1 ≠ 3 ∧ anc e.2 ≠ 3) := fun h => hAB ⟨e, he, h⟩
      rcases e with ⟨a, b⟩
      exact mem_eligHorNoAB_iff.mpr ⟨hel, by tauto⟩
    by_cases hAC : ∃ e ∈ hor, anc e.1 ≠ 3 ∧ anc e.2 = 3
    · obtain ⟨e₀, he₀, ha1, ha2⟩ := hAC
      obtain ⟨hnc, hne⟩ := NormalizeTight.normAC_ok e₀ (hnoAB e₀ he₀) ha1 ha2
      let ncode := NormalizeTight.normAC e₀.1 e₀.2
      let f' := f ∘ TreeChart.fullAut ncode
      have hF' := SingleHub44.farTree_comp_ac hF (TreeChart.isAut_fullAut ncode)
        (TreeChart.fullAut_fix_three hnc).2
      have h1018 : G.Adj (f' 10) (f' 18) := MixedHub43.adj_of_normEdge hne (hhor_v e₀ he₀).2.2.2
      obtain ⟨hor', _, hnd', hlen', hv', hall'⟩ := MixedHub43.horiz_extract_tree C.conn hF'.tree
      have hmem1018 : (10, 18) ∈ hor' := hall' 10 18 (by decide) (by decide) (by decide) h1018
      have hnoAB' : ∀ e ∈ hor', e ∈ eligHorNoAB := by
        intro e he
        have hv := hv' e he
        have hel := mem_eligHorTree_of_tight C tight hF' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
        have hσ := TreeChart.isAut_fullAut ncode
        have ha_lt : TreeChart.fullAut ncode e.1 < 22 := (hσ.2.1 e.1 (by omega)).1
        have hb_lt : TreeChart.fullAut ncode e.2 < 22 := (hσ.2.1 e.2 hv.2.2.1).1
        have ha_10 : 10 ≤ TreeChart.fullAut ncode e.1 :=
          ten_le_of_lay _ ha_lt ((hσ.2.1 e.1 (by omega)).2.1.trans (lay_three e.1 (by omega) hv.1))
        have hb_10 : 10 ≤ TreeChart.fullAut ncode e.2 :=
          ten_le_of_lay _ hb_lt ((hσ.2.1 e.2 hv.2.2.1).2.1.trans (lay_three e.2 hv.2.2.1 (by omega)))
        have hne_s : TreeChart.fullAut ncode e.1 ≠ TreeChart.fullAut ncode e.2 :=
          fun eq => by have := hσ.2.2.1 e.1 (by omega) e.2 hv.2.2.1 eq; omega
        have hmem_orig : normEdge (TreeChart.fullAut ncode) e ∈ hor := by
          unfold normEdge
          rcases lt_or_gt_of_ne hne_s with hlt | hgt
          · simp only [Nat.le_of_lt hlt, ↓reduceIte]
            exact hhor_all _ _ ha_10 hlt hb_lt hv.2.2.2
          · have hng : ¬(TreeChart.fullAut ncode e.1 ≤ TreeChart.fullAut ncode e.2) := by omega
            simp only [hng, ↓reduceIte]
            exact hhor_all _ _ hb_10 hgt ha_lt hv.2.2.2.symm
        have h3_orig : anc (TreeChart.fullAut ncode e.1) = 3 ∨ anc (TreeChart.fullAut ncode e.2) = 3 := by
          have hm := hnoAB _ hmem_orig
          unfold normEdge at hm; dsimp only at hm; split_ifs at hm
          · exact (mem_eligHorNoAB_iff.mp hm).2
          · exact (mem_eligHorNoAB_iff.mp hm).2.symm
        have h3_e : anc e.1 = 3 ∨ anc e.2 = 3 := by
          rw [← fullAut_anc_three ncode (List.mem_range.mpr hnc) e.1
              (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩),
            ← fullAut_anc_three ncode (List.mem_range.mpr hnc) e.2
              (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩)]
          exact h3_orig
        rcases e with ⟨a, b⟩; exact mem_eligHorNoAB_iff.mpr ⟨hel, h3_e⟩
      obtain ⟨i, j, hi, hj, hij, h1ne, h2ne, hperm⟩ :=
        extract_two_other (d := (10, 18)) hnd' (by omega) hmem1018 hnoAB'
      have hdeg' : ∀ l, 10 ≤ l → l < 22 → G.degree (f' l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
        simp only [TreeChart.excessOf]
        exact C.cubic (f' l) (C.ne_of_far hF'.far (by rw [(hF'.tree.dists_three hl hl').1]))
      have hfeas : isFeas [] [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] [] = true :=
        MixedHub43.isFeas_of_tree hF'.tree hdeg' (hperm.nodup_iff.mp hnd')
          (fun e he => hv' e (hperm.mem_iff.mpr he)) (rlist := []) List.nodup_nil (fun _ h => nomatch h)
      have hok := NormalizeTight.lookup3h0f_AC_ok hi hj hij h1ne h2ne hfeas
      rcases hres : NormalizeTight.lookup3h0f_AC i j with ⟨code, rep⟩
      rw [hres] at hok
      exact false_of_3h0f_lookup C hn hF' hb4
        (fun e he => (hv' e (hperm.mem_iff.mpr he)).2.2.2)
        (fun a b ha hab hb hadj => hperm.mem_iff.mp (hall' a b ha hab hb hadj))
        hok.1 hok.2.1 hok.2.2
    -- Case 3: all three horizontal edges lie inside branch `3` (`eligHorC`).
    · have hallC : ∀ e ∈ hor, anc e.1 = 3 ∧ anc e.2 = 3 := by
        intro e he
        have hm := (mem_eligHorNoAB_iff.mp (hnoAB e he)).2
        have hv := hhor_v e he
        have hlt18 : ∀ u ∈ TreeChart.parents, ∀ v ∈ TreeChart.parents, u < v → anc u = 3 → anc v = 3 := by
          decide
        rcases hm with h1 | h2
        · exact ⟨h1, hlt18 e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
            e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 h1⟩
        · by_contra hne; exact hAC ⟨e, he, fun h => hne ⟨h, h2⟩, h2⟩
      have hsubC : hor.Sublist eligHorC := by
        have h1 : hor.Sublist eligHorTree :=
          sublist_filter_of hhor_sub fun e he => by
            have := (mem_eligHorTree_iff.mp (helig e he)).2.2.2
            simp [this]
        exact sublist_filter_of h1 fun e he => by
          have := hallC e he; simp [this]
      have hhl3 : hor.length = 3 := by omega
      rcases hhor_eq : hor with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | _⟩⟩⟩
      · simp [hhor_eq] at hhl3
      · simp [hhor_eq] at hhl3
      · simp [hhor_eq] at hhl3
      · rw [hhor_eq] at hsubC hhor_nd hhor_v hhor_all
        have he1m : e₁ ∈ eligHorC := hsubC.subset (by simp)
        have he2m : e₂ ∈ eligHorC := hsubC.subset (by simp)
        have he3m : e₃ ∈ eligHorC := hsubC.subset (by simp)
        let i := eligHorC.idxOf e₁
        let j := eligHorC.idxOf e₂
        let k := eligHorC.idxOf e₃
        have hi : i < 6 := List.idxOf_lt_length_of_mem he1m
        have hj : j < 6 := List.idxOf_lt_length_of_mem he2m
        have hk : k < 6 := List.idxOf_lt_length_of_mem he3m
        have hij : i < j := sublist_idx_lt eligHorC_nodup
          ((List.Sublist.cons_cons e₁ (List.Sublist.cons_cons e₂ (List.nil_sublist [e₃]))).trans hsubC)
        have hjk : j < k := sublist_idx_lt eligHorC_nodup
          ((List.Sublist.cons e₁ (List.Sublist.cons_cons e₂ (List.Sublist.cons_cons e₃ .slnil))).trans hsubC)
        have hgi : eligHorC.getD i (18, 19) = e₁ := by
          simp [i, List.getD_eq_getElem?_getD, List.getElem?_idxOf he1m]
        have hgj : eligHorC.getD j (18, 19) = e₂ := by
          simp [j, List.getD_eq_getElem?_getD, List.getElem?_idxOf he2m]
        have hgk : eligHorC.getD k (18, 19) = e₃ := by
          simp [k, List.getD_eq_getElem?_getD, List.getElem?_idxOf he3m]
        have hdeg : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
          simp only [TreeChart.excessOf]
          exact C.cubic (f l) (C.ne_of_far hF.far (by rw [(hF.tree.dists_three hl hl').1]))
        have hfeas : isFeas [] [eligHorC.getD i (18, 19), eligHorC.getD j (18, 19),
            eligHorC.getD k (18, 19)] [] = true := by
          rw [hgi, hgj, hgk]
          exact MixedHub43.isFeas_of_tree hF.tree hdeg hhor_nd hhor_v (rlist := []) List.nodup_nil
            (fun _ h => nomatch h)
        have hok := NormalizeTight.lookup3h0f_C_ok i (List.mem_range.mpr hi)
          j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) hij hjk hfeas
        rcases hres : NormalizeTight.lookup3h0f_C i j k with ⟨code, rep⟩
        rw [hres, hgi, hgj, hgk] at hok
        exact false_of_3h0f_lookup C hn hF hb4
          (fun e he => (hhor_v e he).2.2.2) hhor_all hok.1 hok.2.1 hok.2.2
      · simp [hhor_eq] at hhl3

/-- **Single hub, order 40.** With one vertex of degree greater than three and all others cubic,
a graph of diameter at most four with no `C₄` and no `C₈` does not have order `40` when the hub
has a vertex at distance four. -/
theorem false_of_40 {h : V} (hdiam : DiamLE G 4) (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hx : ∃ x, G.dist h x = 4)
    (hn : Fintype.card V = 40) : False := by
  let C : SingleHubCore.Core G h := ⟨hdiam, hdeg, hcub, no4, no8⟩
  have tight : SingleHubRim.FarTight G h := fun {y} hy => by
    have hid := C.far_identity hy
    have hne1 := horiz_ne_one (G := G) y 1
    have h2 := no_a2 C hn hy
    have b3 := no_b3 C hn hy
    exact ⟨by omega, h2, by omega, b3⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨f, hF⟩ := SingleHubRim.exists_farTree_of_tight C tight hx
  have hb4le := SingleHubRim.surplus_four_le_two_of_tight C tight hx
  have hid := C.far_identity hx
  obtain ⟨h1, h2, b2, b3⟩ := tight hx
  obtain ⟨t, ht⟩ := even_horiz (G := G) x 3
  have hcases : (horiz G x 3 = 4 ∧ surplus G x 4 = 2) ∨ (horiz G x 3 = 6 ∧ surplus G x 4 = 0) := by
    omega
  rcases hcases with ⟨h4, b4⟩ | ⟨h6, b4⟩
  · exact false_of_2h2f C tight hn hF h4 b4
  · exact false_of_3h0f C tight hn hF h6 b4

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40
