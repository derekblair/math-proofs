import JumpStarRecovery

/-! # A network with explicit vertex codes and pair order

Use the actual matrix indices plus one and the filtered enumeration
of increasing colour pairs. Only the two bounds that depend on the
order of the injectors need to be checked on the new shape.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork PartiteClique

variable (g : GraphCode) (k : ℕ)

noncomputable def copies : PartiteGraph k where
  V _ := Fin g.m
  Vfin := fun _ => inferInstance
  Vdec := fun _ => inferInstance
  code _ x := x.val + 1
  code_pos _ _ := Nat.succ_pos _
  code_inj := fun _ _ _ h => Fin.ext (Nat.succ.inj h)
  N := g.m
  code_le _ x := x.isLt
  edgeSet := (ofSimpleGraph g.graph k).edgeSet

theorem ordered :
    mcliqueCount (copies g k) = k.factorial * kcliqueCount g.graph k :=
  mcliqueCount_ofSimpleGraph g.graph k

variable {k} (hk : 2 ≤ k)

noncomputable def shape : Shape k (copies g k) where
  m := FinEnum.card (Pair k)
  ord := FinEnum.equiv.symm
  U := radixU k g.m
  hk := hk

theorem pair_count : (shape g hk).m = (mkNetwork (copies g k) hk).m :=
  show FinEnum.card (Pair k) = Fintype.card (Pair k) from FinEnum.card_eq_fintypeCard

theorem shape_le : (shape g hk).m ≤ k^2 :=
  (pair_count g hk).le.trans (mkShape_m_le (copies g k) hk)

noncomputable def net : Network k (copies g k) where
  toShape := shape g hk
  B := radixB k g.m
  C := radixC k g.m
  H := radixH k g.m
  W := radixW k g.m
  hB := (mkNetwork (copies g k) hk).hB
  hC := (mkNetwork (copies g k) hk).hC
  hU := by
    change (shape g hk).m * _ * _ ≤ _
    rw [pair_count]
    exact (mkNetwork (copies g k) hk).hU
  hHm := by
    change 2 * (shape g hk).m + 2 < _
    rw [pair_count]
    exact (mkNetwork (copies g k) hk).hHm
  hHe := by
    have h := sum_card_Edge_le (shape g hk) (shape_le g hk)
    change 2 * (∑ a, Fintype.card (Edge (shape g hk) a)) + 2 < radixH k g.m
    change (∑ a, Fintype.card (Edge (shape g hk) a)) ≤ k^2 * g.m^2 at h
    unfold radixH
    rw [mul_assoc 2 (k^2) (g.m^2)]
    omega
  hW := by
    have h := sum_payload_le (shape g hk) (radixB k g.m) (radixC k g.m) hk (shape_le g hk)
    exact lt_of_le_of_lt h (Nat.lt_succ_self _)

theorem anchors : 1 + 2 * (net g hk).m + k = k^2 + 1 := by
  change 1 + 2 * (shape g hk).m + k = _
  rw [pair_count,anchorCount_mkNetwork]

theorem carry_pos : 1 ≤ (net g hk).U := mkNetwork_U_pos (copies g k) hk

theorem right_count (i : Fin k) : dR (net g hk).sh i = i.val := by
  unfold dR
  rw [Fintype.card_subtype,rights_card,card_pairs_right,Fin.card_filter_val_lt,min_eq_right i.isLt.le]

theorem left_count (i : Fin k) : dL (net g hk).sh i = k-1-i.val := by
  have h := dL_add_dR (net g hk).sh i
  rw [right_count] at h
  omega

#print axioms copies
#print axioms ordered
#print axioms shape
#print axioms pair_count
#print axioms shape_le
#print axioms net
#print axioms anchors
#print axioms carry_pos
#print axioms right_count
#print axioms left_count
end JumpStar.Matrix
