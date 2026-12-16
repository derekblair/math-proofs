import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeA2
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeB3
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeTight

/-!
# A single hub at order 39

**Theorem** (`SingleHub39.false_of_39`). Let `G` have diameter at most four, one vertex `h` of
degree greater than three and all other vertices cubic, with a vertex at distance four from `h`.
If `G` has no `C₄` and no `C₈`, its order is not `39`.

The proof proceeds in three non-circular stages from `SingleHubCore.Core.far_identity` (`n = 39`):
1. `no_a2`: no far vertex has `horiz₂ = 2` (forcing `0h1f` on the two `L2Chart` modes, normalized
   to `4` orbits via `SingleHub39.NormalizeA2` and refuted by `SingleHub39.CertsA2`).
2. `no_b3`: no far vertex has `surplus₃ = 1` (forcing `1h1f` or `0h3f` on `MergedChart`, normalized
   to `47` orbits via `SingleHub39.NormalizeB3` and refuted by `SingleHub39.CertsB3`).
3. Every far vertex is therefore tight (`SingleHubRim.FarTight`), so `horiz₃ + b₄ = 7` with
   `horiz₃` even and `b₄ ≤ 2`, leaving only `3h1f` (`horiz₃ = 6, b₄ = 1`), normalized via
   `SingleHub39.NormalizeTight` to `290` orbits and refuted across all branch-`3` rim hub
   placements and all hub degrees by `SingleHub39.CertsTight`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39

open SimpleGraph Finset RootedTree MixedHub43.Defs SingleHub40.Defs SingleHub39.Defs SingleHub40

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Stage 1 (`n = 39`): no far vertex has `horiz₂ = 2` (`0h1f`) -/

private theorem orbitsA2_spec : ∀ o ∈ CertsA2.orbitsA2,
    10 ≤ o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 < 20 ∧ L2Chart.l2anc o.1 o.2.1 = L2Chart.l2anc o.1 o.2.2 ∧
    20 + 1 + (L2Chart.freshSlots [] [] [o.2]).length = 39 := by decide +kernel

private theorem no_a2 {h x : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 39)
    (hx : G.dist h x = 4) : horiz G x 2 = 0 := by
  have hid := C.far_identity hx
  have hne1 := horiz_ne_one (G := G) x 1
  have hne2 := horiz_ne_one (G := G) x 2
  obtain ⟨k3, hk3⟩ := even_horiz (G := G) x 3
  by_contra h2ne
  have h2 : horiz G x 2 = 2 := by omega
  have h1 : horiz G x 1 = 0 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have b4 : surplus G x 4 = 1 := by omega
  obtain ⟨m, f, hL⟩ := L2Chart.exists_l2tree C.conn
    (fun hv => C.cubic _ (C.ne_of_far hx (by omega))) h1 h2 b2 b3
  obtain ⟨rlist, -, -, hrlen, hrv, hrall⟩ := L2Chart.fold_extract_l2tree C.conn hL C.no4 C.no8
  rcases hr_eq : rlist with _ | ⟨⟨r, fd⟩, _ | _⟩
  · simp [hr_eq] at hrlen; omega
  · rw [hr_eq] at hrv hrall
    obtain ⟨dr, hfd_mem, -, -, -, -, -, ar1, ar2⟩ := hrv (r, fd) List.mem_cons_self
    have hok := NormalizeA2.lookupA2_ok m fd hfd_mem
    rcases hres : NormalizeA2.lookupA2 m fd.1 fd.2 with ⟨code, rep⟩
    rw [hres] at hok
    obtain ⟨hrep, hnorm⟩ := hok
    obtain ⟨hr1, hr12, hr2, hranc, hslot⟩ := orbitsA2_spec (m, rep) hrep
    let f' := f ∘ L2Chart.l2Aut m code
    have hL' := hL.comp (L2Chart.isL2Aut_l2Aut m code)
    have har' : G.Adj r (f' rep.1) ∧ G.Adj r (f' rep.2) := by
      rcases MixedHub43.normEdge_eq_iff hnorm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by change G.Adj r (f (L2Chart.l2Aut m code rep.1)); rw [e1]; exact ar1,
               by change G.Adj r (f (L2Chart.l2Aut m code rep.2)); rw [e2]; exact ar2⟩
      · exact ⟨by change G.Adj r (f (L2Chart.l2Aut m code rep.1)); rw [e1]; exact ar2,
               by change G.Adj r (f (L2Chart.l2Aut m code rep.2)); rw [e2]; exact ar1⟩
    have hdeg : ∀ l, 10 ≤ l → l < 20 → G.degree (f' l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
      simp only [TreeChart.excessOf]
      exact C.cubic (f' l) (C.ne_of_far hx (by rw [hL'.dist_three hl hl']))
    have hhor_all : ∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f' a) (f' b) → (a, b) ∈ ([] : List (ℕ × ℕ)) :=
      fun a b ha hab hb hadj =>
        (not_adj_of_horiz_eq_zero h3 (hL'.dist_three ha (by omega)) (hL'.dist_three (by omega) hb) hadj).elim
    let rlist' : List (V × ℕ × ℕ) := [(r, rep)]
    have hr_v' : ∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
        L2Chart.l2anc m t.2.1 = L2Chart.l2anc m t.2.2 ∧ G.Adj t.1 (f' t.2.1) ∧ G.Adj t.1 (f' t.2.2) := by
      intro t ht; simp only [rlist', List.mem_singleton] at ht; subst ht
      exact ⟨dr, hr1, hr12, hr2, hranc, har'.1, har'.2⟩
    have hr_all' : ∀ w, G.dist x w = 4 → 2 ≤ nbrAt G x w 3 → w ∈ rlist'.map Prod.fst :=
      fun w dw nw => by simpa [rlist'] using hrall w dw nw
    obtain ⟨g, -, hEr, hE, hCl, hfar, hsurj, -⟩ :=
      L2Chart.exists_labels C.conn hL' (near := []) (hor := []) (rlist := rlist') hdeg
        List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) hhor_all (by simp [rlist']) hr_v'
        (fun w dw => L2Chart.nbrAt_le_two_of_l2tree C.conn hL' C.no4 C.no8 dw) hr_all' hslot
    have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
    obtain ⟨p, hp1, hp2, hgp, -⟩ := hsurj h hxh
    exact false_of_chart_init0 C hn g hEr hE hCl hfar hp2 hgp
      (CertsA2.refuted_a2 (m, rep) hrep p (G.degree h) (mem_s39RimL2_iff.mpr ⟨hp1, hp2⟩))
  · simp [hr_eq] at hrlen; omega

/-! ### Stage 2 (`n = 39`): no far vertex has `surplus₃ = 1` (`1h1f` and `0h3f`) -/

private theorem orbitsB3_spec : ∀ o ∈ CertsB3.orbitsB3,
    o.1.Nodup ∧ (∀ e ∈ o.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    o.2.Nodup ∧ (∀ e ∈ o.2, 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) ∧
    21 + o.2.length + (MergedChart.freshSlots [] o.1 o.2).length = 39 := by decide +kernel

private theorem false_of_mtree_orbit {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hn : Fintype.card V = 39) (hx : G.dist h x = 4) (hM : MergedTree.IsMTree G x f)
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
  have hslot' : 21 + rlist.length + (MergedChart.freshSlots [] o.1 (rlist.map Prod.snd)).length = 39 := by
    have hlen : rlist.length = o.2.length := by rw [← hrsnd, List.length_map]
    rw [hrsnd, hlen]; exact hslot
  obtain ⟨g, -, hEr, hE, hCl, hfar, hsurj, -⟩ :=
    MergedChart.exists_labels C.conn hM hdeg h1nd h1v hhor_adj hhor_all hr_nd hr_v
      (fun r dr => MixedHub43.nbrAt_le_two_of_mtree C.conn hM C.no4 C.no8 dr) hslot'
  rw [hrsnd] at hEr hE hCl
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
  obtain ⟨p, hp1, hp2, hgp⟩ := hsurj h hxh
  exact false_of_chart_init0 C hn g hEr hE hCl hfar hp2 hgp
    (CertsB3.refuted_b3 o ho p (G.degree h) (mem_s39RimM_iff.mpr ⟨hp1, hp2⟩))

private theorem no_b3 {h x : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 39)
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
  have hsum : 2 * hor.length + rlist.length = 3 := by omega
  have hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
    simp only [TreeChart.excessOf]
    exact C.cubic (f l) (C.ne_of_far hx (by rw [hM.dist_three hl hl']))
  rcases hhor_eq : hor with _ | ⟨⟨a, b⟩, _ | _⟩
  · -- `0h3f`: no horizontal edges, three folds
    have hrl3 : rlist.length = 3 := by rw [hhor_eq] at hsum; simp at hsum; exact hsum
    rcases hr_eq : rlist with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, _ | _⟩⟩⟩
    · simp [hr_eq] at hrl3
    · simp [hr_eq] at hrl3
    · simp [hr_eq] at hrl3
    · rw [hr_eq] at hr_sub hr_nd hr_v
      have hsub3 : [t₁.2, t₂.2, t₃.2].Sublist validMFolds := by simpa using hr_sub
      have ht1m : t₁.2 ∈ validMFolds := hsub3.subset (by simp)
      have ht2m : t₂.2 ∈ validMFolds := hsub3.subset (by simp)
      have ht3m : t₃.2 ∈ validMFolds := hsub3.subset (by simp)
      let i := validMFolds.idxOf t₁.2
      let j := validMFolds.idxOf t₂.2
      let k := validMFolds.idxOf t₃.2
      have hi : i < 8 := List.idxOf_lt_length_of_mem ht1m
      have hj : j < 8 := List.idxOf_lt_length_of_mem ht2m
      have hk : k < 8 := List.idxOf_lt_length_of_mem ht3m
      have hij : i < j := sublist_idx_lt MixedHub43.validMFolds_nodup
        ((List.Sublist.cons_cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.nil_sublist [t₃.2]))).trans hsub3)
      have hjk : j < k := sublist_idx_lt MixedHub43.validMFolds_nodup
        ((List.Sublist.cons t₁.2 (List.Sublist.cons_cons t₂.2 (List.Sublist.cons_cons t₃.2 .slnil))).trans hsub3)
      have hgi : validMFolds.getD i (11, 12) = t₁.2 := by
        simp [i, List.getD_eq_getElem?_getD, List.getElem?_idxOf ht1m]
      have hgj : validMFolds.getD j (11, 12) = t₂.2 := by
        simp [j, List.getD_eq_getElem?_getD, List.getElem?_idxOf ht2m]
      have hgk : validMFolds.getD k (11, 12) = t₃.2 := by
        simp [k, List.getD_eq_getElem?_getD, List.getElem?_idxOf ht3m]
      have hfeas : mIsFeas [] [] [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12),
          validMFolds.getD k (11, 12)] = true := by
        rw [hgi, hgj, hgk]
        exact MixedHub43.mIsFeas_of_mtree hM hdeg List.nodup_nil (fun _ h => nomatch h) hr_nd
          (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
      have hok := NormalizeB3.lookupB3_0h3f_ok i (List.mem_range.mpr hi)
        j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) hij hjk hfeas
      rcases hres : NormalizeB3.lookupB3_0h3f i j k with ⟨code, rep⟩
      rw [hres, hgi, hgj, hgk] at hok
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
    · simp [hr_eq] at hrl3
  · -- `1h1f`: one horizontal edge `(a, b)`, one fold
    have hrl1 : rlist.length = 1 := by rw [hhor_eq] at hsum; simp at hsum; omega
    rcases hr_eq : rlist with _ | ⟨t, _ | _⟩
    · simp [hr_eq] at hrl1
    · rw [hhor_eq] at hhor_nd hhor_v hhor_all
      rw [hr_eq] at hr_sub hr_nd hr_v
      obtain ⟨ha1, hab, hb2, hadj⟩ := hhor_v (a, b) List.mem_cons_self
      have htm : t.2 ∈ validMFolds := hr_sub.subset (by simp)
      let fi := validMFolds.idxOf t.2
      have hfi : fi < 8 := List.idxOf_lt_length_of_mem htm
      have hgfi : validMFolds.getD fi (11, 12) = t.2 := by
        simp [fi, List.getD_eq_getElem?_getD, List.getElem?_idxOf htm]
      have hfeas : mIsFeas [] [(a, b)] [validMFolds.getD fi (11, 12)] = true := by
        rw [hgfi]
        exact MixedHub43.mIsFeas_of_mtree hM hdeg hhor_nd hhor_v hr_nd
          (fun t' ht' => let hv := hr_v t' ht'; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
      have hok := NormalizeB3.lookupB3_1h1f_ok a (MergedChart.mem_mparents_iff.mpr ⟨ha1, by omega⟩)
        b (MergedChart.mem_mparents_iff.mpr ⟨by omega, hb2⟩) hab fi (List.mem_range.mpr hfi) hfeas
      rcases hres : NormalizeB3.lookupB3_1h1f a b fi with ⟨code, rep⟩
      rw [hres, hgfi] at hok
      obtain ⟨hrep, hhmap, hfmap⟩ := hok
      obtain ⟨-, h1v, h2nd, h2v, -⟩ := orbitsB3_spec rep hrep
      have hσ := isMAut_mAut code
      have hM' := SingleHubHex41.isMTree_comp hM hσ
      have ⟨hadj', hall'⟩ := MixedHub43.mhoriz_transfer hM hσ hhmap h1v
        (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rw [hd]; exact hadj)
        hhor_all
      obtain ⟨rlist', hsnd', hnd', hv'⟩ := MixedHub43.mfold_transfer hM hσ h2v hr_nd
        (fun t' ht' => let hv := hr_v t' ht'; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩)
        hfmap h2nd
      exact false_of_mtree_orbit C hn hx hM' hrep hadj' hall' hsnd' hnd' hv'
    · simp [hr_eq] at hrl1
  · rw [hhor_eq] at hsum; simp at hsum; omega

/-! ### Stage 3 (`n = 39`): tight far root (`3h1f`) -/

private theorem orbitsT3h1f_spec : ∀ hor ∈ CertsTight.orbitsT3h1f,
    hor.Nodup ∧ (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) ∧
    22 + 1 + (TreeChart.freshSlots [] hor [(18, 20)]).length = 39 := by decide +kernel

private theorem false_of_3h1f_lookup {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hn : Fintype.card V = 39) (hF : SingleHubFar.FarTree G h x f)
    {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20))
    (hr_all : ∀ w, G.dist x w = 4 → 2 ≤ nbrAt G x w 3 → w ∈ [r])
    {hor : List (ℕ × ℕ)} (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    {code : ℕ} {rep : List (ℕ × ℕ)} (hcode : code < 1024)
    (hstab : normEdge (TreeChart.fullAut code) (18, 20) = (18, 20))
    (hrep : rep ∈ CertsTight.orbitsT3h1f)
    (hmap : mapsEdgeSet (TreeChart.fullAut code) rep hor = true) : False := by
  obtain ⟨hrep_nd, hrep_v, hslot⟩ := orbitsT3h1f_spec rep hrep
  have hσ := TreeChart.isAut_fullAut code
  have hF' := SingleHub44.farTree_comp_ac hF hσ (TreeChart.fullAut_fix_three hcode).2
  have ⟨hadj', hall'⟩ := MixedHub43.horiz_transfer hF.tree hσ hmap hrep_v hhor_adj hhor_all
  have har' : G.Adj r ((f ∘ TreeChart.fullAut code) 18) ∧
      G.Adj r ((f ∘ TreeChart.fullAut code) 20) := by
    rcases MixedHub43.normEdge_eq_iff hstab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (TreeChart.fullAut code 18)); rw [e1]; exact hr18,
             by change G.Adj r (f (TreeChart.fullAut code 20)); rw [e2]; exact hr20⟩
    · exact ⟨by change G.Adj r (f (TreeChart.fullAut code 18)); rw [e1]; exact hr20,
             by change G.Adj r (f (TreeChart.fullAut code 20)); rw [e2]; exact hr18⟩
  let rlist' : List (V × ℕ × ℕ) := [(r, (18, 20))]
  have hr_v' : ∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 ((f ∘ TreeChart.fullAut code) t.2.1) ∧
      G.Adj t.1 ((f ∘ TreeChart.fullAut code) t.2.2) := by
    intro t ht; simp only [rlist', List.mem_singleton] at ht; subst ht; dsimp only
    exact ⟨dr, by decide, by decide, by decide, by decide, har'.1, har'.2⟩
  exact false_of_tree_chart C hn hF' hrep_nd hrep_v hadj' hall' (by simp [rlist']) hr_v'
    (fun w dw nw => by simpa [rlist'] using hr_all w dw nw) hslot
    (fun hub D hhub => CertsTight.refuted_t3h1f rep hrep hub D hhub)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Helper to transfer the single fold `[(r, (18, 20))]` across an anchor automorphism stabilizing
`{18, 20}`. -/
private theorem fold_adj_of_stab {f : ℕ → V} {r : V} {code : ℕ}
    (hstab : normEdge (TreeChart.fullAut code) (18, 20) = (18, 20))
    (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20)) :
    G.Adj r ((f ∘ TreeChart.fullAut code) 18) ∧ G.Adj r ((f ∘ TreeChart.fullAut code) 20) := by
  rcases MixedHub43.normEdge_eq_iff hstab with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨by change G.Adj r (f (TreeChart.fullAut code 18)); rw [e1]; exact hr18,
           by change G.Adj r (f (TreeChart.fullAut code 20)); rw [e2]; exact hr20⟩
  · exact ⟨by change G.Adj r (f (TreeChart.fullAut code 18)); rw [e1]; exact hr20,
           by change G.Adj r (f (TreeChart.fullAut code 20)); rw [e2]; exact hr18⟩

private theorem false_of_3h1f {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hn : Fintype.card V = 39)
    (hF : SingleHubFar.FarTree G h x f) (h6 : horiz G x 3 = 6) (hb4 : surplus G x 4 = 1) : False := by
  -- Extract the unique fold and normalize it to `(18, 20)`.
  obtain ⟨rlist0, -, -, hrlen0, hrv0, hrall0⟩ :=
    MixedHub43.fold_extract_tree C.conn hF.tree C.no4 C.no8
  rcases hr0_eq : rlist0 with _ | ⟨⟨r, ⟨i₁, j₁⟩⟩, _ | _⟩
  · simp [hr0_eq] at hrlen0; omega
  · rw [hr0_eq] at hrv0 hrall0
    obtain ⟨dr, -, hi₁, hij₁, hj₁', -, a₁, a₂⟩ := hrv0 (r, (i₁, j₁)) List.mem_cons_self
    dsimp only at dr hi₁ hij₁ hj₁' a₁ a₂
    have hf1 := SingleHubRim.fold_labels_of_tight C tight hF dr hi₁ (by omega) (by omega) hj₁'
      (by omega) a₁ a₂
    obtain ⟨σ₁, hσ₁, h1s, h2s, hm₁⟩ :=
      SingleHub44.normalize_Cn i₁ j₁ (by omega) hi₁ hj₁' (by omega) (by omega) hf1.1 hf1.2.1 hf1.2.2
    let f₁ := f ∘ σ₁
    have hF₁ : SingleHubFar.FarTree G h x f₁ := SingleHub44.farTree_comp hF hσ₁ h1s h2s
    have ar₁ : G.Adj r (f₁ 18) ∧ G.Adj r (f₁ 20) := by
      rcases hm₁ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by change G.Adj r (f (σ₁ 18)); rw [e1]; exact a₁,
               by change G.Adj r (f (σ₁ 20)); rw [e2]; exact a₂⟩
      · exact ⟨by change G.Adj r (f (σ₁ 18)); rw [e1]; exact a₂,
               by change G.Adj r (f (σ₁ 20)); rw [e2]; exact a₁⟩
    have hr_all : ∀ w, G.dist x w = 4 → 2 ≤ nbrAt G x w 3 → w ∈ [r] :=
      fun w dw nw => by simpa using hrall0 w dw nw
    -- Extract the three horizontal edges of `f₁`.
    obtain ⟨hor, hhor_sub, hhor_nd, hhor_len, hhor_v, hhor_all⟩ :=
      MixedHub43.horiz_extract_tree C.conn hF₁.tree
    have helig : ∀ e ∈ hor, e ∈ eligHorTree := fun e he =>
      let hv := hhor_v e he; mem_eligHorTree_of_tight C tight hF₁ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    -- Helper: image of an edge in `hor'` lies in `hor` under `fullAut ncode`.
    have orig_mem : ∀ (ncode : ℕ) {e : ℕ × ℕ}, 10 ≤ e.1 → e.1 < e.2 → e.2 < 22 →
        G.Adj ((f₁ ∘ TreeChart.fullAut ncode) e.1) ((f₁ ∘ TreeChart.fullAut ncode) e.2) →
        normEdge (TreeChart.fullAut ncode) e ∈ hor := by
      intro ncode e h1 h2 h3 hadj
      have hσ := TreeChart.isAut_fullAut ncode
      have ha_lt : TreeChart.fullAut ncode e.1 < 22 := (hσ.2.1 e.1 (by omega)).1
      have hb_lt : TreeChart.fullAut ncode e.2 < 22 := (hσ.2.1 e.2 h3).1
      have ha_10 : 10 ≤ TreeChart.fullAut ncode e.1 :=
        ten_le_of_lay _ ha_lt ((hσ.2.1 e.1 (by omega)).2.1.trans (lay_three e.1 (by omega) h1))
      have hb_10 : 10 ≤ TreeChart.fullAut ncode e.2 :=
        ten_le_of_lay _ hb_lt ((hσ.2.1 e.2 h3).2.1.trans (lay_three e.2 h3 (by omega)))
      have hne_s : TreeChart.fullAut ncode e.1 ≠ TreeChart.fullAut ncode e.2 :=
        fun eq => by have := hσ.2.2.1 e.1 (by omega) e.2 h3 eq; omega
      unfold normEdge
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · simp only [Nat.le_of_lt hlt, ↓reduceIte]
        exact hhor_all _ _ ha_10 hlt hb_lt hadj
      · have hng : ¬(TreeChart.fullAut ncode e.1 ≤ TreeChart.fullAut ncode e.2) := by omega
        simp only [hng, ↓reduceIte]
        exact hhor_all _ _ hb_10 hgt ha_lt hadj.symm
    -- Case 1: at least one AB horizontal edge (`anc e.1 ≠ 3 ∧ anc e.2 ≠ 3`).
    by_cases hAB : ∃ e ∈ hor, anc e.1 ≠ 3 ∧ anc e.2 ≠ 3
    · obtain ⟨e₀, he₀, ha1, ha2⟩ := hAB
      obtain ⟨hnc, hstab, hne⟩ := NormalizeTight.normAB_ok e₀ (helig e₀ he₀) ha1 ha2
      let ncode := NormalizeTight.normAB e₀.1 e₀.2
      let f' := f₁ ∘ TreeChart.fullAut ncode
      have hF' := SingleHub44.farTree_comp_ac hF₁ (TreeChart.isAut_fullAut ncode)
        (TreeChart.fullAut_fix_three hnc).2
      have ar' := fold_adj_of_stab hstab ar₁.1 ar₁.2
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
      have hfeas : isFeas [] [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)]
          [(18, 20)] = true :=
        MixedHub43.isFeas_of_tree hF'.tree hdeg' (hperm.nodup_iff.mp hnd')
          (fun e he => hv' e (hperm.mem_iff.mpr he)) (rlist := [(r, (18, 20))]) (by simp)
          (fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht; dsimp only
            exact ⟨dr, by decide, by decide, by decide, ar'.1, ar'.2⟩)
      have hok := NormalizeTight.lookup3h1f_AB_ok hi hj hij h1ne h2ne hfeas
      rcases hres : NormalizeTight.lookup3h1f_AB i j with ⟨code, rep⟩
      rw [hres] at hok
      exact false_of_3h1f_lookup C hn hF' dr ar'.1 ar'.2 hr_all
        (fun e he => (hv' e (hperm.mem_iff.mpr he)).2.2.2)
        (fun a b ha hab hb hadj => hperm.mem_iff.mp (hall' a b ha hab hb hadj))
        hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
    -- Case 2: no AB edge.
    · have hnoAB : ∀ e ∈ hor, e ∈ eligHorNoAB := by
        intro e he
        have hel := helig e he
        have hne : ¬(anc e.1 ≠ 3 ∧ anc e.2 ≠ 3) := fun h => hAB ⟨e, he, h⟩
        rcases e with ⟨a, b⟩
        exact mem_eligHorNoAB_iff.mpr ⟨hel, by tauto⟩
      -- Case 2a: at least one AC/BC edge touching `18` or `20`.
      by_cases hAC18 : ∃ e ∈ hor, anc e.1 ≠ 3 ∧ (e.2 = 18 ∨ e.2 = 20)
      · obtain ⟨e₀, he₀, ha1, hb18⟩ := hAC18
        obtain ⟨hnc, hstab, hne⟩ := NormalizeTight.normAC18_ok e₀ (hnoAB e₀ he₀) ha1 hb18
        let ncode := NormalizeTight.normAC18 e₀.1 e₀.2
        let f' := f₁ ∘ TreeChart.fullAut ncode
        have hF' := SingleHub44.farTree_comp_ac hF₁ (TreeChart.isAut_fullAut ncode)
          (TreeChart.fullAut_fix_three hnc).2
        have ar' := fold_adj_of_stab hstab ar₁.1 ar₁.2
        have h1018 : G.Adj (f' 10) (f' 18) := MixedHub43.adj_of_normEdge hne (hhor_v e₀ he₀).2.2.2
        obtain ⟨hor', _, hnd', hlen', hv', hall'⟩ := MixedHub43.horiz_extract_tree C.conn hF'.tree
        have hmem1018 : (10, 18) ∈ hor' := hall' 10 18 (by decide) (by decide) (by decide) h1018
        have hnoAB' : ∀ e ∈ hor', e ∈ eligHorNoAB := by
          intro e he
          have hv := hv' e he
          have hel := mem_eligHorTree_of_tight C tight hF' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
          have hmem_orig := orig_mem ncode hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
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
        have hfeas : isFeas [] [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)]
            [(18, 20)] = true :=
          MixedHub43.isFeas_of_tree hF'.tree hdeg' (hperm.nodup_iff.mp hnd')
            (fun e he => hv' e (hperm.mem_iff.mpr he)) (rlist := [(r, (18, 20))]) (by simp)
            (fun t ht => by
              simp only [List.mem_singleton] at ht; subst ht; dsimp only
              exact ⟨dr, by decide, by decide, by decide, ar'.1, ar'.2⟩)
        have hok := NormalizeTight.lookup3h1f_AC18_ok hi hj hij h1ne h2ne hfeas
        rcases hres : NormalizeTight.lookup3h1f_AC18 i j with ⟨code, rep⟩
        rw [hres] at hok
        exact false_of_3h1f_lookup C hn hF' dr ar'.1 ar'.2 hr_all
          (fun e he => (hv' e (hperm.mem_iff.mpr he)).2.2.2)
          (fun a b ha hab hb hadj => hperm.mem_iff.mp (hall' a b ha hab hb hadj))
          hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
      -- Case 2b: no AB edge and no AC18 edge.
      · have hno18 : ∀ e ∈ hor, e ∈ eligHorNo18_20 := by
          intro e he
          rcases e with ⟨a, b⟩
          exact mem_eligHorNo18_20_iff.mpr ⟨hnoAB (a, b) he, fun h => hAC18 ⟨(a, b), he, h⟩⟩
        by_cases hAC19 : ∃ e ∈ hor, anc e.1 ≠ 3 ∧ (e.2 = 19 ∨ e.2 = 21)
        · obtain ⟨e₀, he₀, ha1, hb19⟩ := hAC19
          obtain ⟨hnc, hstab, hne⟩ := NormalizeTight.normAC19_ok e₀ (hno18 e₀ he₀) ha1 hb19
          let ncode := NormalizeTight.normAC19 e₀.1 e₀.2
          let f' := f₁ ∘ TreeChart.fullAut ncode
          have hF' := SingleHub44.farTree_comp_ac hF₁ (TreeChart.isAut_fullAut ncode)
            (TreeChart.fullAut_fix_three hnc).2
          have ar' := fold_adj_of_stab hstab ar₁.1 ar₁.2
          have h1019 : G.Adj (f' 10) (f' 19) := MixedHub43.adj_of_normEdge hne (hhor_v e₀ he₀).2.2.2
          obtain ⟨hor', _, hnd', hlen', hv', hall'⟩ := MixedHub43.horiz_extract_tree C.conn hF'.tree
          have hmem1019 : (10, 19) ∈ hor' := hall' 10 19 (by decide) (by decide) (by decide) h1019
          have hno18' : ∀ e ∈ hor', e ∈ eligHorNo18_20 := by
            intro e he
            have hv := hv' e he
            have hel := mem_eligHorTree_of_tight C tight hF' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
            have hmem_orig := orig_mem ncode hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
            have hno_orig := hno18 _ hmem_orig
            have h1p := TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩
            have h2p := TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩
            have h3_orig : anc (TreeChart.fullAut ncode e.1) = 3 ∨ anc (TreeChart.fullAut ncode e.2) = 3 := by
              by_cases hle : TreeChart.fullAut ncode e.1 ≤ TreeChart.fullAut ncode e.2
              · have heq : normEdge (TreeChart.fullAut ncode) e =
                    (TreeChart.fullAut ncode e.1, TreeChart.fullAut ncode e.2) := by
                  simp [normEdge, hle]
                have hno' := hno_orig; rw [heq] at hno'
                exact (mem_eligHorNoAB_iff.mp (mem_eligHorNo18_20_iff.mp hno').1).2
              · have heq : normEdge (TreeChart.fullAut ncode) e =
                    (TreeChart.fullAut ncode e.2, TreeChart.fullAut ncode e.1) := by
                  simp [normEdge, hle]
                have hno' := hno_orig; rw [heq] at hno'
                exact (mem_eligHorNoAB_iff.mp (mem_eligHorNo18_20_iff.mp hno').1).2.symm
            have h3_e : anc e.1 = 3 ∨ anc e.2 = 3 := by
              rw [← fullAut_anc_three ncode (List.mem_range.mpr hnc) e.1 h1p,
                ← fullAut_anc_three ncode (List.mem_range.mpr hnc) e.2 h2p]
              exact h3_orig
            have hnot18 : ¬(anc e.1 ≠ 3 ∧ (e.2 = 18 ∨ e.2 = 20)) := by
              rintro ⟨ha_ne3, hb_18⟩
              have hsa_ne3 : anc (TreeChart.fullAut ncode e.1) ≠ 3 :=
                fun h3 => ha_ne3 ((fullAut_anc_three ncode (List.mem_range.mpr hnc) e.1 h1p).mp h3)
              have hsb_18 : TreeChart.fullAut ncode e.2 = 18 ∨ TreeChart.fullAut ncode e.2 = 20 := by
                rwa [fullAut_stab1f_1820 ncode (List.mem_range.mpr hnc) hstab e.2 h2p]
              have hlt_sa_sb : TreeChart.fullAut ncode e.1 < TreeChart.fullAut ncode e.2 := by
                have hlt18 : ∀ u ∈ TreeChart.parents, anc u ≠ 3 → u < 18 := by decide
                have h1lt := hlt18 _ (TreeChart.mem_parents_iff.mpr
                  ⟨ten_le_of_lay _ ((TreeChart.isAut_fullAut ncode).2.1 e.1 (by omega)).1
                    (((TreeChart.isAut_fullAut ncode).2.1 e.1 (by omega)).2.1.trans (lay_three e.1 (by omega) hv.1)),
                   ((TreeChart.isAut_fullAut ncode).2.1 e.1 (by omega)).1⟩) hsa_ne3
                omega
              have heq : normEdge (TreeChart.fullAut ncode) e =
                  (TreeChart.fullAut ncode e.1, TreeChart.fullAut ncode e.2) := by
                simp [normEdge, Nat.le_of_lt hlt_sa_sb]
              have hno' := hno_orig; rw [heq] at hno'
              exact (mem_eligHorNo18_20_iff.mp hno').2 ⟨hsa_ne3, hsb_18⟩
            rcases e with ⟨a, b⟩
            exact mem_eligHorNo18_20_iff.mpr ⟨mem_eligHorNoAB_iff.mpr ⟨hel, h3_e⟩, hnot18⟩
          obtain ⟨i, j, hi, hj, hij, h1ne, h2ne, hperm⟩ :=
            extract_two_other (d := (10, 19)) hnd' (by omega) hmem1019 hno18'
          have hdeg' : ∀ l, 10 ≤ l → l < 22 → G.degree (f' l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
            simp only [TreeChart.excessOf]
            exact C.cubic (f' l) (C.ne_of_far hF'.far (by rw [(hF'.tree.dists_three hl hl').1]))
          have hfeas : isFeas [] [(10, 19), eligHorNo18_20.getD i (10, 19), eligHorNo18_20.getD j (10, 19)]
              [(18, 20)] = true :=
            MixedHub43.isFeas_of_tree hF'.tree hdeg' (hperm.nodup_iff.mp hnd')
              (fun e he => hv' e (hperm.mem_iff.mpr he)) (rlist := [(r, (18, 20))]) (by simp)
              (fun t ht => by
                simp only [List.mem_singleton] at ht; subst ht; dsimp only
                exact ⟨dr, by decide, by decide, by decide, ar'.1, ar'.2⟩)
          have hok := NormalizeTight.lookup3h1f_AC19_ok hi hj hij h1ne h2ne hfeas
          rcases hres : NormalizeTight.lookup3h1f_AC19 i j with ⟨code, rep⟩
          rw [hres] at hok
          exact false_of_3h1f_lookup C hn hF' dr ar'.1 ar'.2 hr_all
            (fun e he => (hv' e (hperm.mem_iff.mpr he)).2.2.2)
            (fun a b ha hab hb hadj => hperm.mem_iff.mp (hall' a b ha hab hb hadj))
            hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
        -- Case 3: all three horizontal edges lie inside branch `3` (`eligHorC`).
        · have hallC : ∀ e ∈ hor, anc e.1 = 3 ∧ anc e.2 = 3 := by
            intro e he
            have hm := (mem_eligHorNoAB_iff.mp (hnoAB e he)).2
            have hv := hhor_v e he
            have hlt18 : ∀ u ∈ TreeChart.parents, ∀ v ∈ TreeChart.parents, u < v → anc u = 3 → anc v = 3 := by
              decide
            have hanc3_vals : ∀ v ∈ TreeChart.parents, anc v = 3 → (v = 18 ∨ v = 20) ∨ (v = 19 ∨ v = 21) := by
              decide
            rcases hm with h1 | h2
            · exact ⟨h1, hlt18 e.1 (TreeChart.mem_parents_iff.mpr ⟨hv.1, by omega⟩)
                e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) hv.2.1 h1⟩
            · by_contra hne
              have ha_ne : anc e.1 ≠ 3 := fun h => hne ⟨h, h2⟩
              rcases hanc3_vals e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, hv.2.2.1⟩) h2 with h18 | h19
              · exact hAC18 ⟨e, he, ha_ne, h18⟩
              · exact hAC19 ⟨e, he, ha_ne, h19⟩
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
            have hdeg₁ : ∀ l, 10 ≤ l → l < 22 → G.degree (f₁ l) = 3 + TreeChart.excessOf [] l := fun l hl hl' => by
              simp only [TreeChart.excessOf]
              exact C.cubic (f₁ l) (C.ne_of_far hF₁.far (by rw [(hF₁.tree.dists_three hl hl').1]))
            have hfeas : isFeas [] [eligHorC.getD i (18, 19), eligHorC.getD j (18, 19),
                eligHorC.getD k (18, 19)] [(18, 20)] = true := by
              rw [hgi, hgj, hgk]
              exact MixedHub43.isFeas_of_tree hF₁.tree hdeg₁ hhor_nd hhor_v
                (rlist := [(r, (18, 20))]) (by simp)
                (fun t ht => by
                  simp only [List.mem_singleton] at ht; subst ht; dsimp only
                  exact ⟨dr, by decide, by decide, by decide, ar₁.1, ar₁.2⟩)
            have hok := NormalizeTight.lookup3h1f_C_ok i (List.mem_range.mpr hi)
              j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) hij hjk hfeas
            rcases hres : NormalizeTight.lookup3h1f_C i j k with ⟨code, rep⟩
            rw [hres, hgi, hgj, hgk] at hok
            exact false_of_3h1f_lookup C hn hF₁ dr ar₁.1 ar₁.2 hr_all
              (fun e he => (hhor_v e he).2.2.2) hhor_all
              hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
          · simp [hhor_eq] at hhl3
  · simp [hr0_eq] at hrlen0; omega

/-- **Single hub, order 39.** With one vertex of degree greater than three and all others cubic,
a graph of diameter at most four with no `C₄` and no `C₈` does not have order `39` when the hub
has a vertex at distance four. -/
theorem false_of_39 {h : V} (hdiam : DiamLE G 4) (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hx : ∃ x, G.dist h x = 4)
    (hn : Fintype.card V = 39) : False := by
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
  exact false_of_3h1f C tight hn hF (by omega) (by omega)

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39
