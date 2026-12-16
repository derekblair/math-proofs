import MathProofs.PolyspacePoset.MidpointPair

/-! The binary scan has twice as many nodes as leaves minus
one. Charge its nodes separately from the two recursive calls
and their return steps at each accepted leaf. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

variable {s : Sample} {p : Signed s} {k : ℕ} {b q : Part s}

theorem midpoint_scan (ih : Evaluates p k) (g : admissible p b q)
    (small : 2 ≤ q.card) (size : q.card ≤ k+1)
    (u : Names s) (l : Part s) (h : l ⊆ q) (sub : u.toFinset ⊆ q)
    (d : u.length ≤ s.n) (a : Job ℕ) (z : Strip)
    (w : scanning s.n k u.length + z.length ≤ capacity s.n) :
    let r := scan (combine p k b q) u l a
    ∃ t, t+4*a.cost.time+1 ≤ 4*r.cost.time+2*2^u.length ∧
      Trace s t (state (a.out : Value s) (search p b q u l ++ z))
        (state (r.out : Value s) z) := by
  have base : block s.n ≤ room s.n k := Nat.le_add_left ..
  induction u generalizing l a z with
  | nil =>
    have first : Trace s 1 (state (a.out : Value s) (search p b q [] l ++ z))
        (checkAt p b q l a.out z) := by
      apply single (search_fits g.1 b q l d) (by unfold scanning at w; omega)
      rw [search,List.append_assoc]
      apply step_rule (k := 5)
      exact ⟨p,b,q,l,z,g.2.1,g.2.2.1,h.trans g.2.2.1,rfl,rfl⟩
    simp only [scan,combine,List.length_nil,pow_zero]
    by_cases yes : test q (q.card/2) l
    · rw [checkAt,ite_eq_left yes] at first
      rw [ite_eq_left yes]
      obtain ⟨t,ht,r⟩ := midpoint_pair ih g small size h yes a.out z w
      simp only [combinePaths,together,reuse,unit,Nat.cast_add,Nat.cast_mul]
      exact ⟨1+t,by omega,first.chain r⟩
    · rw [checkAt,ite_eq_right yes] at first
      rw [ite_eq_right yes]
      exact ⟨1,by omega,first⟩
  | cons x xs rec =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at sub
    rw [List.length_cons] at d w
    have first : Trace s 1 (state (a.out : Value s) (search p b q (x::xs) l ++ z))
        (state (a.out : Value s) (both p b q x xs l ++ z)) := by
      apply single (search_fits (u := x::xs) g.1 b q l d) (by unfold scanning at w; omega)
      rw [search,List.append_assoc]
      apply step_rule (k := 6)
      exact ⟨p,b,q,x,xs,l,z,h.trans g.2.2.1,rfl,rfl⟩
    have e : scanning s.n k (xs.length+1) = scanning s.n k xs.length+block s.n := by
      unfold scanning
      rw [Nat.succ_mul (xs.length+2),Nat.add_assoc]
    rw [e] at w
    have dx := Nat.le_of_succ_le d
    have r := (search_fits g.1 b q (insert x l) dx).short
    obtain ⟨t,ht,left⟩ := rec l h sub.2 dx a (search p b q xs (insert x l) ++ z)
      (by rw [List.length_append]; omega)
    obtain ⟨v,hv,right⟩ := rec (insert x l) (Finset.insert_subset sub.1 h) sub.2 dx
      (scan (combine p k b q) xs l a) z (by omega)
    rw [both,List.append_assoc] at first
    simp only [scan,List.length_cons,pow_succ]
    exact ⟨1+t+v,by omega,(first.chain left).chain right⟩

end Weighted

end PolyspacePoset.Store.Physical.Builder
