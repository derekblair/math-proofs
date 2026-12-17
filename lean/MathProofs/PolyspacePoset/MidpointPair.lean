import MathProofs.PolyspacePoset.WeightedTrace

/-! For an accepted midpoint the suspended right interval is
replaced by the saved sum and left result before the second
descent. Only one child runs at a time. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

variable {s : Sample} {p : Signed s} {k : ℕ} {b q l : Part s}

theorem children_valid (g : admissible p b q) (h : l ⊆ q) :
    admissible p b l ∧ admissible p (b ∪ l) (q \ l) := by
  have u := h.trans g.2.2.1
  refine ⟨⟨g.1,g.2.1,u,Disjoint.mono_right h g.2.2.2⟩,g.1,
    Finset.union_subset g.2.1 u,Finset.sdiff_subset.trans g.2.2.1,?_⟩
  simp only [Finset.disjoint_left,Finset.mem_union,Finset.mem_sdiff]
  rintro i (hi | hi) ⟨a,c⟩
  · exact Finset.disjoint_left.mp g.2.2.2 hi a
  · exact c hi

theorem midpoint_pair (ih : Evaluates p k) (g : admissible p b q)
    (small : 2 ≤ q.card) (size : q.card ≤ k+1) (h : l ⊆ q)
    (yes : test q (q.card/2) l) (a : Value s) (z : Strip)
    (w : scanning s.n k 0 + z.length ≤ capacity s.n) :
    ∃ t ≤ 4*((job p k b l).cost.time+(job p k (b ∪ l) (q \ l)).cost.time)+2,
      Trace s t (state a (forkAt p b q l a ++ z))
        (state (a+(job p k b l).out*(job p k (b ∪ l) (q \ l)).out : Value s) z) := by
  have bal := Ideal.balance (show Ideal q l (q.card/2) from ⟨h,yes.1,yes.2⟩)
  have := yes.1
  obtain ⟨gl,gr⟩ := children_valid g h
  let x := ((job p k b l).out : Value s)
  let y := ((job p k (b ∪ l) (q \ l)).out : Value s)
  have r := resume_fits g.1 (b ∪ l) (q \ l) a
  have j := join_fits s a x
  have rlen := r.short
  have jlen := j.short
  have room0 : block s.n ≤ room s.n k := Nat.le_add_left ..
  change room s.n k+2*block s.n + z.length ≤ _ at w
  obtain ⟨t,ht,left⟩ := ih _ _ gl (by omega) a (resume p (b ∪ l) (q \ l) a ++ z)
    (by rw [List.length_append]; omega)
  have next : Trace s 1 (state x (resume p (b ∪ l) (q \ l) a ++ z))
      (state x (call p (b ∪ l) (q \ l) ++ (join s a x ++ z))) := by
    apply single r (by omega)
    rw [resume,List.append_assoc,List.append_assoc]
    apply step_rule (k := 7)
    exact ⟨p,_,_,a,z,gr.2.2.1,rfl,rfl⟩
  obtain ⟨t',ht',right⟩ := ih _ _ gr (by omega) x (join s a x ++ z)
    (by rw [List.length_append]; omega)
  have done : Trace s 1 (state y (join s a x ++ z)) (state (a+x*y) z) := by
    apply single j (by omega)
    rw [join,List.append_assoc,List.append_assoc]
    apply step_rule (k := 8)
    exact ⟨a,x,z,rfl,rfl⟩
  rw [forkAt,List.append_assoc]
  refine ⟨t+1+t'+1,by omega,?_⟩
  exact ((left.chain next).chain right).chain done

end Weighted

end PolyspacePoset.Store.Physical.Builder
