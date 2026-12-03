module

public import K4D9P.Cell43.Comp
public import K4D9P.Q6
public import K4D9P.Cell43.Pat

/-!
K4D9P.Cell43.Setup — from the KGen framework to `HypJ` (bridge item B5; Δ = 9 port of K4D10G.Cell43.Setup for phase B1; native, Neon review pending).
`sc_of`, `free_of`: strong clique / C₈-freeness in K4D10 form. `label`: a finset of size q as `e : Nat → V`.
`acct`: `|C| ≤ (6 − |F|) + Σ_x n_x + e(H − U)` for a labelling `uu` of `U` (F = non-adjacent pairs `Fof6`).
`gU_of`, `Fdeg_of`, `pattern_rep`: the 64 adjacency patterns of `G[U]`, each a relabelling of one of the 11 atlas
graphs `REPS` (concrete Bool/Nat data only). `HypJ.relabelU`, `HypJ.setQ`: change the U- and Q-labellings.
`count7`, `count6`: `e(H − U) = popc` of the Q-mask when the labelled set contains every edge avoiding U.
-/

@[expose] public section
namespace K4D9P.Cell43
open SimpleGraph KGen K4D9C K4D10M K4D9P

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sc_of (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) :
    SC G (edgeInducedGraph G C hC.1) := by
  refine ⟨edgeInducedGraph_le G C hC.1, fun a b c d hab hcd => ?_⟩
  obtain ⟨x, y, hx, hy, h⟩ := hC.2 _ hab _ hcd
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
    rcases h with h | h <;> simp_all

theorem free_of (G : SimpleGraph V) (hC8 : IsC2kFree G 4) : ¬ cycleGraph 8 ⊑ G := fun h => by
  obtain ⟨u, p, hp, hl⟩ := (cycleGraph_isContained_iff (by decide)).1 h
  exact hC8 ⟨u, p, hp, by omega⟩

theorem label (W : Finset V) (q : Nat) (hW : W.card = q) (hq : 0 < q) :
    ∃ e : Nat → V, (∀ a < q, ∀ b < q, e a = e b → a = b) ∧ (∀ a < q, e a ∈ W) ∧ (∀ v ∈ W, ∃ a < q, e a = v) := by
  let f := W.equivFinOfCardEq hW
  refine ⟨fun a => if h : a < q then (f.symm ⟨a, h⟩).1 else (f.symm ⟨0, hq⟩).1, ?_, ?_, ?_⟩
  · intro a ha b hb h
    simp only [ha, hb, dite_true] at h
    have := f.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  · intro a ha; simp only [ha, dite_true]; exact (f.symm _).2
  · intro v hv
    refine ⟨(f ⟨v, hv⟩).1, (f ⟨v, hv⟩).2, ?_⟩
    simp only [(f ⟨v, hv⟩).2, dite_true]
    simp

def pat (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) : List Bool :=
  UP.map fun p => decide (G.Adj (uu p.1) (uu p.2))

theorem pat_get (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) (x y : Nat) (hx : x < 4) (hy : y < 4)
    (hxy : x ≠ y) : (pat G uu).getD (pix x y) false = decide (G.Adj (uu x) (uu y)) := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;>
    simp_all [pat, pix, UP, G.adj_comm]

theorem gU_of (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    ∀ x < 4, ∀ y < 4, x ≠ y → (G.Adj (uu x) (uu y) ↔ isF (Fof6 (pat G uu)) x y = false) := by
  intro x hx y hy hxy
  have hp : pat G uu = [(pat G uu).getD 0 false, (pat G uu).getD 1 false, (pat G uu).getD 2 false,
      (pat G uu).getD 3 false, (pat G uu).getD 4 false, (pat G uu).getD 5 false] := by simp [pat, UP]
  have h := gU_bool ((pat G uu).getD 0 false) ((pat G uu).getD 1 false) ((pat G uu).getD 2 false)
    ((pat G uu).getD 3 false) ((pat G uu).getD 4 false) ((pat G uu).getD 5 false) x hx y hy hxy
  rw [← hp, pat_get G uu x y hx hy hxy] at h
  rw [h]; simp

theorem pat_eq (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    pat G uu = [(pat G uu).getD 0 false, (pat G uu).getD 1 false, (pat G uu).getD 2 false,
      (pat G uu).getD 3 false, (pat G uu).getD 4 false, (pat G uu).getD 5 false] := by simp [pat, UP]

theorem Fdeg_of (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) : ∀ v < 4, dF (Fof6 (pat G uu)) v =
    ((List.range 4).filter fun w => w != v && isF (Fof6 (pat G uu)) v w).length := by
  rw [pat_eq G uu]; exact Fdeg_bool _ _ _ _ _ _

theorem pattern_rep (G : SimpleGraph V) [DecidableRel G.Adj] (uu : Nat → V) :
    ∃ r < 11, ∃ s ∈ S4, (REPS.getD r []).length = (Fof6 (pat G uu)).length ∧
      ∀ x < 4, ∀ y < 4, isF (REPS.getD r []) x y = isF (Fof6 (pat G uu)) (s.getD x 0) (s.getD y 0) := by
  have h := pattern_bool ((pat G uu).getD 0 false) ((pat G uu).getD 1 false) ((pat G uu).getD 2 false)
    ((pat G uu).getD 3 false) ((pat G uu).getD 4 false) ((pat G uu).getD 5 false)
  rw [← pat_eq G uu] at h
  obtain ⟨r, hr, hs⟩ := List.any_eq_true.1 h
  obtain ⟨s, hs, hok⟩ := List.any_eq_true.1 hs
  simp only [repOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  exact ⟨r, List.mem_range.1 hr, s, hs, hok.1, fun x hx y hy => hok.2 x hx y hy⟩


variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)}

omit [Fintype V] in
theorem image_perm4 (σ : Nat → Nat) (hσ : ∀ a < 4, σ a < 4) (hinj : ∀ a < 4, ∀ b < 4, σ a = σ b → a = b) :
    (Finset.range 4).image σ = Finset.range 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hσ a (Finset.mem_range.1 ha))
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]

theorem HypJ.relabelU {need : Nat} (H : HypJ G C uu e q cq F need) (σ : Nat → Nat) (hσ : ∀ a < 4, σ a < 4)
    (hinj : ∀ a < 4, ∀ b < 4, σ a = σ b → a = b) (F' : List (Nat × Nat))
    (hF : ∀ x < 4, ∀ y < 4, isF F' x y = isF F (σ x) (σ y))
    (hFd : ∀ v < 4, dF F' v = ((List.range 4).filter fun w => w != v && isF F' v w).length)
    (need' : Nat) (hn : need' ≤ need) : HypJ G C (fun x => uu (σ x)) e q cq F' need' := by
  have himg := image_perm4 σ hσ hinj
  have hU : Uset (fun x => uu (σ x)) = Uset uu := by
    unfold Uset
    rw [show (fun x => uu (σ x)) = uu ∘ σ from rfl, ← Finset.image_image, himg]
  have hsum : ∀ f : Nat → Nat, ∑ x ∈ Finset.range 4, f (σ x) = ∑ x ∈ Finset.range 4, f x := by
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
    rw [this, this, this, this]
    omega

theorem HypJ.setQ {need : Nat} {e0 : Nat → V} {q0 : Nat} {cq0 : List (Nat × Nat)}
    (H : HypJ G C uu e0 q0 cq0 F need) (e : Nat → V) (q : Nat) (cq : List (Nat × Nat))
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b) (ue : ∀ x < 4, ∀ a < q, uu x ≠ e a)
    (cQ : ∀ a < q, ∀ b < q, (C.Adj (e a) (e b) ↔ adjQ cq a b = true)) (cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q) :
    HypJ G C uu e q cq F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, einj, ue, H.gU, cQ, cqlt, H.Fdeg, H.big⟩

end K4D9P.Cell43
end
