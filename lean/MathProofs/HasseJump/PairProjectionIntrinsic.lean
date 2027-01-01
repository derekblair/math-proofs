import MathProofs.HasseJump.PairProjectionPatterns
import MathProofs.HasseJump.PairProjectionReduction

/-! # Removing the supplied list from the extension problem

The only data transmitted in the intrinsic problem are the numbered
order. Its parameter is the least number of vertices whose removal
from its Hasse graph leaves consistently oriented stars.
-/

namespace HasseJump.PairProjection.Intrinsic
open HasseTreedepth Param Finset
open WeightedCNF (Problem Parsimonious pull_count)

def selection (P : Poset) :=
  (List.range P.code.N).filter fun i => decide (i ∈ pack (patterns P))

variable (P : Poset)

theorem valid : Modulator.ValidList P.code.N (selection P) := by
  have small (i) (m : i ∈ selection P) : i < P.code.N :=
    List.mem_range.mp (List.mem_filter.mp m).1
  have nd : (selection P).Nodup := List.nodup_range.filter _
  refine ⟨small,?_⟩
  rw [← List.toFinset_card_of_nodup nd]
  symm
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · exact fun _ h => List.mem_toFinset.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    have m := List.mem_toFinset.mp hi
    exact ⟨⟨i,small i m⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

theorem fits_selection : Fits P (deletionSet P.code.N (selection P)) := by
  apply (hits_iff P _).mp
  intro r h
  have ne (s) (m : s ∈ patterns P) : s ≠ [] :=
    List.ne_nil_of_length_pos (by rw [(pattern_size P s m).1]; decide)
  obtain ⟨i,hi,inPack⟩ := pack_hits (patterns P) ne r h
  have lt := (pattern_size P r h).2 i hi
  have sel : i ∈ selection P :=
    List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true inPack⟩
  exact ⟨i,hi,mem_image.mpr ⟨⟨i,lt⟩,mem_filter.mpr ⟨mem_univ _,sel⟩,rfl⟩⟩

theorem selection_bounds :
    distance P ≤ (selection P).length ∧ (selection P).length ≤ 4 * distance P := by
  refine ⟨(distance_le P _ (fits_selection P)).trans_eq (valid P).2.symm,?_⟩
  obtain ⟨A,good,eq⟩ := attained P
  have size := pack_bound (patterns P) (A.image Fin.val)
    (fun r m => (pattern_size P r m).1.le) ((hits_iff P A).mpr good)
  have sub : (selection P).toFinset ⊆ (pack (patterns P)).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)
  have nd : (selection P).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd]
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans
    (size.trans (Nat.mul_le_mul_left 4 (card_image_le.trans_eq eq))))

theorem pts_selection {M : CostModel} : PTS M selection := by
  have chosen : PTS M fun p : Poset => pack (patterns p) := pts_patterns.comp pts_pack
  exact PTS.filter₂ (P := fun p i => decide (i ∈ pack (patterns p)))
    (PTS.range' (pts_posetCode.comp pts_N)) (Frontier.Transfer.pts_member (pts_up chosen) PTS.snd)

def supply : Uniform :=
  ⟨⟨(P,selection P),valid P,⟨(fits_selection P).choose⟩⟩,fits_selection P⟩

def strip (x : Uniform) := x.val.val.1

theorem pts_supply {M : CostModel} : PTS M supply :=
  (PTS.ident.pair pts_selection).recode fun _ => rfl

theorem pts_strip {M : CostModel} : PTS M strip := by
  have raw : PTS M fun x : Uniform => x.val.val := PTS.ident.recode fun _ => rfl
  exact raw.fst'

theorem strip_le (x : Uniform) : distance (strip x) ≤ stars.param x :=
  (distance_le (strip x) (deletionSet x.val.val.1.code.N x.val.val.2) x.property).trans_eq
    x.val.property.1.2.symm

noncomputable def orders : Parameterized where
  I := Poset
  size x := x.code.N
  param := distance

noncomputable def problem : Problem := ⟨orders,fun p => p.code.count⟩

noncomputable def provide (M : CostModel) : Parsimonious M problem small :=
  Parsimonious.ofMap (P := problem) (Q := small) supply (fun _ => rfl)
    (FPTComputable.of_pt (P := orders) (pts_supply (M := M)).1 polyIn_csize_posets)
    (4 * ·) (fun x => (selection_bounds x).2) ⟨fun _ => 1,1,fun p => by
      change p.code.N ≤ 1 * (p.code.N+1)^1
      simp⟩

noncomputable def forget (M : CostModel) : Parsimonious M small problem :=
  Parsimonious.ofMap (P := small) (Q := problem) strip (fun _ => rfl)
    (FPTComputable.of_pt (P := stars) (pts_strip (M := M)).1 (by
      obtain ⟨a,b,h⟩ := Modulator.source_size
      exact ⟨a,b,fun x => h x.val⟩))
    id strip_le ⟨fun _ => 1,1,fun x => by
      change stars.size x ≤ 1 * (stars.size x+1)^1
      simp⟩

theorem counter_iff {M : CostModel} :
    FPTComputable M orders (fun p => p.code.count) ↔ FPTComputable M stars countStars :=
  ⟨pull_count (forget M),pull_count (provide M)⟩

theorem four_iff {M : CostModel} :
    FPTComputable M AnchorOrder.fours AnchorOrder.countFour ↔
      FPTComputable M orders (fun p => p.code.count) :=
  equivalent.trans counter_iff.symm

end HasseJump.PairProjection.Intrinsic
