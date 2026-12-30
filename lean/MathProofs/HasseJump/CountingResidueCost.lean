import MathProofs.HasseJump.CountingResidues

/-! # Executing the prime-residue plan without a full counter -/

namespace HasseJump.WeightedCNF.ResiduePlan
open HasseTreedepth Param AnchorOrder

variable {P : Problem} {M : CostModel} (r : ResiduePlan M P)

theorem replies_time (h : FPTComputable M divFour.toParameterized residue) :
    ∃ v, M.Runs (List.map returned) v ∧ FPTBound P.base fun x => v (r.ask x) := by
  obtain ⟨_,_,_,_,f,d,size⟩ := r.cost
  obtain ⟨t,run,g,e,cost⟩ := h
  obtain ⟨a,keep⟩ := M.ident (α := PrimeQuery)
  let time := fun q : PrimeQuery => a + t q
  have step : M.Runs returned time := M.pair keep run
  obtain ⟨c,mapped⟩ := M.mapList step
  let factor := fun k => Param.sup g (2*((r.bound k)^2+1)) * (f k+1)^e
  let each := fun k => a + factor k
  refine ⟨_,mapped,fun k => c * (r.bound k * each k + r.bound k + 1),d*e,fun x => ?_⟩
  let k := P.base.param x
  let N := (P.base.size x+1)^(d*e)
  have pos : 1 ≤ N := one_le_succ_pow _ _
  have bound : csize (r.ask x) ≤ f k * (P.base.size x+1)^d :=
    (Nat.le_add_left _ _).trans (size x)
  have single (q : PrimeQuery) (hq : q ∈ r.ask x) : time q ≤ each k * N := by
    have small := (divFour_size q).trans ((csize_le_of_mem hq).trans bound)
    have u : t q ≤ factor k * N :=
      (cost q).trans (query_bound g e (r.deletions x q hq) small)
    change a + t q ≤ (a + factor k) * N
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) u
  change c * (((r.ask x).map time).sum + (r.ask x).length + 1) ≤
    c * (r.bound k * each k + r.bound k + 1) * N
  rw [Nat.mul_assoc c,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (r.bound k)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
    ((sum_map_le_of_mem (v := time) single).trans (Nat.mul_le_mul_right _ (r.calls x)))
    ((r.calls x).trans (Nat.le_mul_of_pos_right _ pos))) pos)

include r in
theorem fpt (h : FPTComputable M divFour.toParameterized residue) :
    FPTComputable M P.base P.value := by
  obtain ⟨t,u,make,read,f,d,cost⟩ := r.cost
  obtain ⟨_,reply,hv⟩ := r.replies_time h
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  have copy : FPTBound P.base (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have ht : FPTBound P.base t := by
    refine ⟨f,d,fun x => ?_⟩
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (cost x))
  have hu : FPTBound P.base (fun x => u (x,(r.ask x).map returned)) := by
    refine ⟨f,d,fun x => ?_⟩
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (cost x))
  exact ⟨_,M.of_eq (M.comp (M.pair save (M.comp make reply)) read)
    (fun x => (r.correct x).symm),sum_time (sum_time copy (sum_time ht hv)) hu⟩

end HasseJump.WeightedCNF.ResiduePlan
