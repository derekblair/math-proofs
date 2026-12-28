import MathProofs.HasseJump.SignedSccOrder
import MathProofs.HasseJump.SignedIntervalClasses

/-! # No extra Hasse edges in the second probe

The two exterior witnesses survive along the whole interval of a
retained comparison. Every interior witness lies in the same strong
component by monotonicity. This also transports intermediate vertices,
which inclusion of the strict orders alone would not imply.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source)
open Interval (lower upper across thin)

variable (x : Source) (a b : Fin x.1.code.N)

private theorem lower_up (h : lower (cut x) a.val = true) : lower x a.val = true := by
  obtain ⟨z,az,rfl | za⟩ := Interval.below_exists (cut x) a h
  · exact Bool.or_eq_true_iff.mpr (.inl ((active_iff_cut x _).mp az))
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨z.val,(mem_endpoints x z).mpr ((active_iff_cut x z).mp az),
      (Interval.edge_iff x z a).mpr ((rel_iff x z a).mp za).1⟩))

private theorem upper_up (h : upper (cut x) b.val = true) : upper x b.val = true := by
  obtain ⟨z,az,rfl | bz⟩ := Interval.above_exists (cut x) b h
  · exact Bool.or_eq_true_iff.mpr (.inl ((active_iff_cut x _).mp az))
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨z.val,(mem_endpoints x z).mpr ((active_iff_cut x z).mp az),
      (Interval.edge_iff x b z).mpr ((rel_iff x b z).mp bz).1⟩))

theorem between {z : Fin x.1.code.N} (eq : label x a.val = label x b.val)
    (az : x.1.code.rel a z) (zb : x.1.code.rel z b) :
    (order x).code.rel a z ∧ (order x).code.rel z b := by
  have l := mono x a z az
  have r := mono x z b zb
  exact ⟨(rel_iff x a z).mpr ⟨az,by omega⟩,(rel_iff x z b).mpr ⟨zb,by omega⟩⟩

theorem across_iff (eq : label x a.val = label x b.val) :
    across (cut x) a.val b.val = true ↔ across x a.val b.val = true := by
  rw [Interval.across_iff (cut x) a b,Interval.across_iff x a b]
  refine or_congr (or_congr (active_iff_cut x a) (active_iff_cut x b)) ?_
  refine exists_congr fun z => and_congr (active_iff_cut x z) ?_
  exact ⟨fun h => ⟨((rel_iff x a z).mp h.1).1,((rel_iff x z b).mp h.2).1⟩,
    fun h => between x a b eq h.1 h.2⟩

private theorem thin_iff :
    (thin x).code.rel a b ↔ (x.1.code.rel a b ∧ lower x a.val = true) ∧
      upper x b.val = true ∧ across x a.val b.val = true := by
  rw [Interval.across_iff]
  exact Interval.keep_iff x a b

theorem thin_sub (h : (thin (cut x)).code.rel a b) :
    (thin x).code.rel a b ∧ label x a.val = label x b.val := by
  obtain ⟨⟨e,l⟩,r,m⟩ := (thin_iff (cut x) a b).mp h
  obtain ⟨ab,eq⟩ := (rel_iff x a b).mp e
  exact ⟨(thin_iff x a b).mpr
    ⟨⟨ab,lower_up x a l⟩,upper_up x b r,(across_iff x a b eq).mp m⟩,eq⟩

theorem thin_cover (h : Covers (thin (cut x)).code.rel a b) :
    Covers (thin x).code.rel a b := by
  obtain ⟨ab,eq⟩ := thin_sub x a b h.1
  obtain ⟨⟨_,lo⟩,hi,_⟩ := (thin_iff (cut x) a b).mp h.1
  refine ⟨ab,fun z l r => ?_⟩
  obtain ⟨⟨az,_⟩,_,p⟩ := (thin_iff x a z).mp l
  obtain ⟨⟨zb,_⟩,_,q⟩ := (thin_iff x z b).mp r
  obtain ⟨u,v⟩ := between x a b eq az zb
  have low : lower (cut x) z.val = true := by
    obtain ⟨i,ai,e⟩ := Interval.below_exists (cut x) a lo
    have iz : (order x).code.rel i z :=
      e.elim (fun f => f.symm ▸ u) (fun ia => (order x).isPoset.trans i a z ia u)
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨i.val,(mem_endpoints (cut x) i).mpr ai,(Interval.edge_iff (cut x) i z).mpr iz⟩))
  have high : upper (cut x) z.val = true := by
    obtain ⟨j,aj,e⟩ := Interval.above_exists (cut x) b hi
    have zj : (order x).code.rel z j :=
      e.elim (fun f => f ▸ v) ((order x).isPoset.trans z b j v)
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨j.val,(mem_endpoints (cut x) j).mpr aj,(Interval.edge_iff (cut x) z j).mpr zj⟩))
  exact h.2 z ((thin_iff (cut x) a z).mpr
    ⟨⟨u,lo⟩,high,(across_iff x a z ((rel_iff x a z).mp u).2).mpr p⟩)
    ((thin_iff (cut x) z b).mpr
      ⟨⟨v,low⟩,hi,(across_iff x z b ((rel_iff x z b).mp v).2).mpr q⟩)

end HasseJump.Clique.Active.Scc
