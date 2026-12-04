module

public import K4D9R.Pat
public import K4D9U3.Aut
public import K4D9P.Cell43.Count

/-!
K4D9R.Setup — from the KGen framework to `K4D9U3.HypJ` for |U| = 3 (cell (3,4) bridge; NU = 3 port of
K4D9P.Cell43.Setup/Count; native, Neon review pending). `acct3`: `|C| ≤ (3 − |F|) + Σ_x n_x + e(H − U)` for a
labelling `uu` of `U` (F = non-adjacent pairs `Fof3`). `gU_of3`, `Fdeg_of3`, `pattern_rep3`: the 8 adjacency patterns
of `G[U]`, each a relabelling of one of the 4 graphs `REPS3`. `HypJ.relabelU3`, `HypJ.setQ3`: change labellings.
-/

@[expose] public section
namespace K4D9R
open SimpleGraph KGen K4D9C3 K4D10M K4D9U3

variable {V : Type*} [Fintype V] [DecidableEq V]

def pat3 (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) : List Bool :=
  UP3.map fun p => decide (G.Adj (uu p.1) (uu p.2))

theorem pat3_get (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) (x y : Nat) (hx : x < 3) (hy : y < 3)
    (hxy : x ≠ y) : (pat3 G uu).getD (pix3 x y) false = decide (G.Adj (uu x) (uu y)) := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
    simp_all [pat3, pix3, UP3, G.adj_comm]

theorem pat3_eq (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    pat3 G uu = [(pat3 G uu).getD 0 false, (pat3 G uu).getD 1 false, (pat3 G uu).getD 2 false] := by
  simp [pat3, UP3]

theorem gU_of3 (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    ∀ x < 3, ∀ y < 3, x ≠ y → (G.Adj (uu x) (uu y) ↔ isF (Fof3 (pat3 G uu)) x y = false) := by
  intro x hx y hy hxy
  have h := gU_bool3 ((pat3 G uu).getD 0 false) ((pat3 G uu).getD 1 false) ((pat3 G uu).getD 2 false) x hx y hy hxy
  rw [← pat3_eq G uu, pat3_get G uu x y hx hy hxy] at h
  rw [h]; simp

theorem Fdeg_of3 (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) : ∀ v < 3, dF (Fof3 (pat3 G uu)) v =
    ((List.range 3).filter fun w => w != v && isF (Fof3 (pat3 G uu)) v w).length := by
  rw [pat3_eq G uu]; exact Fdeg_bool3 _ _ _

theorem pattern_rep3 (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    ∃ r < 4, ∃ s ∈ S3, (REPS3.getD r []).length = (Fof3 (pat3 G uu)).length ∧
      ∀ x < 3, ∀ y < 3, isF (REPS3.getD r []) x y = isF (Fof3 (pat3 G uu)) (s.getD x 0) (s.getD y 0) := by
  have h := pattern_bool3 ((pat3 G uu).getD 0 false) ((pat3 G uu).getD 1 false) ((pat3 G uu).getD 2 false)
  rw [← pat3_eq G uu] at h
  obtain ⟨r, hr, hs⟩ := List.any_eq_true.1 h
  obtain ⟨s, hs, hok⟩ := List.any_eq_true.1 hs
  simp only [repOK3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  exact ⟨r, List.mem_range.1 hr, s, hs, hok.1, fun x hx y hy => hok.2 x hx y hy⟩

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
  (U : Finset V)

theorem acct3 [DecidableRel (edgeInducedGraph G C hC).Adj] (uu : Nat → V) (huU : ∀ x < 3, uu x ∈ U)
    (hUu : ∀ v ∈ U, ∃ x < 3, uu x = v) :
    C.card ≤ (3 - (Fof3 (pat3 G uu)).length) +
      (nC (edgeInducedGraph G C hC) uu 0 + nC (edgeInducedGraph G C hC) uu 1 + nC (edgeInducedGraph G C hC) uu 2) +
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have hUs : Uset uu = U := by
    ext v; unfold Uset; rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact huU x (Finset.mem_range.1 hx)
    · intro hv; obtain ⟨x, hx, rfl⟩ := hUu v hv; exact ⟨x, Finset.mem_range.2 hx, rfl⟩
  let Gin := UP3.filter fun p => decide (G.Adj (uu p.1) (uu p.2))
  have hF : Fof3 (pat3 G uu) = UP3.filter fun p => !decide (G.Adj (uu p.1) (uu p.2)) :=
    K4D9P.Cell43.zip_map_filter _ UP3
  have hlen : Gin.length + (Fof3 (pat3 G uu)).length = 3 := by
    rw [hF]; have := List.length_eq_length_filter_add (l := UP3) (fun p => decide (G.Adj (uu p.1) (uu p.2)))
    simp only [UP3, List.length_cons, List.length_nil] at this ⊢
    exact this.symm
  let Cin := C.filter fun e => ∀ v ∈ e, v ∈ U
  let Ccr := C.filter fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U
  set Cout := C.filter (fun e => ∀ v ∈ e, v ∉ U) with hCout
  have hsplit : C ⊆ Cin ∪ Ccr ∪ Cout := by
    intro e he
    by_cases h1 : ∀ v ∈ e, v ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h1⟩))
    · by_cases h2 : ∀ v ∈ e, v ∉ U
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2⟩)
      · push Not at h1 h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2, h1⟩))
  have hin : Cin.card ≤ Gin.length := by
    refine (Finset.card_le_card ?_).trans ((Gin.map fun p => s(uu p.1, uu p.2)).toFinset_card_le.trans
      (by rw [List.length_map]))
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.1 he
    rw [List.mem_toFinset, List.mem_map]
    induction e using Sym2.ind with
    | _ a b =>
      have hG : G.Adj a b := hC _ heC
      obtain ⟨i, hi, rfl⟩ := hUu a (hall a (Sym2.mem_mk_left a b))
      obtain ⟨j, hj, rfl⟩ := hUu b (hall b (Sym2.mem_mk_right _ b))
      have hij : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ hG
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨(i, j), List.mem_filter.2 ⟨?_, by simpa using hG⟩, rfl⟩
        simp only [UP3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]; omega
      · refine ⟨(j, i), List.mem_filter.2 ⟨?_, by simpa using hG.symm⟩, Sym2.eq_swap⟩
        simp only [UP3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]; omega
  have hcr : Ccr.card ≤ ∑ x ∈ Finset.range 3, nC (edgeInducedGraph G C hC) uu x := by
    refine (Finset.card_le_card (t := (Finset.range 3).biUnion fun x =>
      (((edgeInducedGraph G C hC).neighborFinset (uu x)) \ Uset uu).image fun w => s(uu x, w)) ?_).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le))
    intro e he
    obtain ⟨heC, ⟨v, hv, hvU⟩, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_biUnion]
    obtain ⟨x, hx, rfl⟩ := hUu v hvU
    have hne : uu x ≠ w := fun h => hwU (h ▸ hvU)
    have he' : e = s(uu x, w) := (Sym2.mem_and_mem_iff hne).1 ⟨hv, hw⟩
    subst he'
    refine ⟨x, Finset.mem_range.2 hx, Finset.mem_image.2 ⟨w, Finset.mem_sdiff.2 ⟨?_, by rw [hUs]; exact hwU⟩, rfl⟩⟩
    rw [SimpleGraph.mem_neighborFinset]; exact heC
  have hsum : ∑ x ∈ Finset.range 3, nC (edgeInducedGraph G C hC) uu x = nC (edgeInducedGraph G C hC) uu 0 +
      nC (edgeInducedGraph G C hC) uu 1 + nC (edgeInducedGraph G C hC) uu 2 := by
    simp [Finset.sum_range_succ]
  have h1 := Finset.card_le_card hsplit
  have h2 := Finset.card_union_le (Cin ∪ Ccr) Cout
  have h3 := Finset.card_union_le Cin Ccr
  omega

end

variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)}

theorem HypJ.relabelU3 {need : Nat} (H : HypJ G C uu e q cq F need) (σ : Nat → Nat) (hσ : ∀ a < 3, σ a < 3)
    (hinj : ∀ a < 3, ∀ b < 3, σ a = σ b → a = b) (F' : List (Nat × Nat))
    (hF : ∀ x < 3, ∀ y < 3, isF F' x y = isF F (σ x) (σ y))
    (hFd : ∀ v < 3, dF F' v = ((List.range 3).filter fun w => w != v && isF F' v w).length)
    (need' : Nat) (hn : need' ≤ need) : HypJ G C (fun x => uu (σ x)) e q cq F' need' := by
  have himg := image_perm4 σ hσ hinj
  have hU : Uset (fun x => uu (σ x)) = Uset uu := by
    unfold Uset
    rw [show (fun x => uu (σ x)) = uu ∘ σ from rfl, ← Finset.image_image, himg]
  have hsum : ∀ f : Nat → Nat, ∑ x ∈ Finset.range 3, f (σ x) = ∑ x ∈ Finset.range 3, f x := by
    intro f
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a ha b hb h => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]
  have hb := H.big
  have hs := hsum (fun y => nC C uu y)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at hs
  refine ⟨H.sc, H.free, H.deg, fun x hx y hy h => hinj x hx y hy (H.uinj _ (hσ x hx) _ (hσ y hy) h),
    H.einj, fun x hx a ha => H.ue _ (hσ x hx) a ha, ?_, H.cQ, H.cqlt, hFd, ?_⟩
  · intro x hx y hy hxy
    rw [hF x hx y hy]
    exact H.gU _ (hσ x hx) _ (hσ y hy) (fun h => hxy (hinj x hx y hy h))
  · have : ∀ x, nC C (fun x => uu (σ x)) x = nC C uu (σ x) := by
      intro x; unfold nC; rw [hU]
    rw [this, this, this]
    omega

theorem HypJ.setQ3 {need : Nat} {e0 : Nat → V} {q0 : Nat} {cq0 : List (Nat × Nat)}
    (H : HypJ G C uu e0 q0 cq0 F need) (e : Nat → V) (q : Nat) (cq : List (Nat × Nat))
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) (ue : ∀ x < 3, ∀ a < q, uu x ≠ e a)
    (cQ : ∀ a < q, ∀ b < q, (C.Adj (e a) (e b) ↔ adjQ cq a b = true)) (cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q) :
    HypJ G C uu e q cq F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, einj, ue, H.gU, cQ, cqlt, H.Fdeg, H.big⟩

end K4D9R
end
