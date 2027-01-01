import MathProofs.Erdos151.RamseyFullLoad
import MathProofs.Erdos151.RamseyDeepTests

/-! At 131 edges with five blanks, 23 private vertices and 39 marks,
the exact blank contribution forces equality in the weighted bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

theorem blank_mass (A : SimpleGraph Point) (L : Point → Label) :
    weighted A (fun x => zeroWt (L x).card) = mass A (blank L) := by
  let w := fun x => zeroWt (L x).card
  have support : supportOf w = blank L := by
    ext x
    by_cases z : (L x).card = 0 <;> simp [supportOf,w,zeroWt,blank,z]
  have one (x) (m : x ∈ blank L) : w x = 1 := by
    simp [w,zeroWt,(mem_filter.mp m).2]
  change weighted A w = _
  rw [← Heavy.restrict_total,support]
  unfold Heavy.total mass
  apply sum_congr rfl
  intro x i
  rw [one x i,one_mul,Heavy.load,sum_congr rfl
    (fun y m => one y (mem_neighbors.mp m).1),sum_const,smul_eq_mul,mul_one]

theorem large_label (excess : 68 < (∑ x, (L x).card) + 2 * (blank L).card + (once L).card) :
    ∃ x, 3 ≤ (L x).card := by
  by_contra! small
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 2 * zeroWt (L x).card + (if x ∈ once L then 1 else 0) ≤ 2 := by
    have := small x
    simp only [mem_once,zeroWt]
    split_ifs <;> omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,empty_weight,← card_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem no_five23 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (m : (∑ x, (X x).card) = 262)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 39) :
    False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  obtain ⟨w,groups⟩ := h.short_group p
  have data : FiveBudget g.graph L w := ⟨h,covers_blanks ok,t,groups⟩
  have tight : 50 ≤ weighted g.graph (fun x => extra (L x).card) := by
    have fee := nine_vertex h (r := 10) fun _ => Or.inl rfl
    have edge := edge_bound h
    have lines := sum_nine ok g long s.le
    rw [g.mass_eq,m,t,p,s] at fee
    rw [g.mass_eq,m,blank_mass,data.four] at edge
    omega
  have ten : (∑ x, extra (L x).card) = 10 := by rw [extra_weight,s,t]
  obtain ⟨x,big⟩ := large_label (L := L) (by omega)
  have pos : x ∈ supportOf (fun y => extra (L y).card) :=
    mem_filter.mpr ⟨mem_univ _,show 0 < (L x).card - 1 by omega⟩
  have low := Heavy.load_five h.thin.tf ten tight pos
  have high := small_load h groups big
  omega

def load131 := deep131.filter fun z => decide (z ≠ (5,23,39))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem load_size : load131.length = 32 ∧ load131.Nodup := by decide +kernel

theorem listed_load131 (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ load131 := by
  refine List.mem_filter.mpr ⟨listed_deep131 m long ok,decide_eq_true ?_⟩
  intro eq
  exact no_five23 long ok m (congrArg Prod.fst eq)
    (congrArg Prod.fst (congrArg Prod.snd eq)) (congrArg Prod.snd (congrArg Prod.snd eq))

theorem reduce_load131 (test : EndpointTest 131 load131) : EndpointTest 131 deep131 := by
  intro X r out L inv _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv (listed_load131 (le_antisymm r.upper r.lower) long ok))

end MarkSums

open MarkSums

theorem bound_from_load_tests {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : DeepSparse) (first : EndpointTest 131 load131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_126_tests G hk n h short sparse (reduce_load131 first) second

end Erdos151
