import MathProofs.C10StrongClique.Six.Closure
import MathProofs.C10StrongClique.Common

/-! The degree-four equality case in the maximal extension forces
a complete bipartite graph. An additional vertex seeing two of its
six outer vertices closes a ten-cycle. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem bipartite (e : Example G H 6) {S C : Finset V} (n : S.card = 10)
    (inc : C ⊆ S) (c : C.card = 4) (link : ∀ a ∈ S \ C, ∀ b ∈ C, H.Adj a b)
    {w : V} (out : w ∉ S) (many : 2 ≤ num H S w) : False := by
  let B := S \ C
  have six : B.card = 6 := by unfold B; rw [card_sdiff_of_subset inc,n,c]
  have away (a : V) (ha : a ∈ H.neighborFinset w ∩ S) : a ∈ B := by
    obtain ⟨h,s⟩ := mem_inter.mp ha
    apply mem_sdiff.mpr
    refine ⟨s,fun t => ?_⟩
    have le : insert w B ⊆ H.neighborFinset a := by
      refine insert_subset_iff.mpr ⟨(H.mem_neighborFinset _ _).mpr
        ((H.mem_neighborFinset _ _).mp h).symm,fun x hx => ?_⟩
      exact (H.mem_neighborFinset _ _).mpr (link x hx a t).symm
    have b := (card_le_card le).trans ((H.card_neighborFinset_eq_degree _).le.trans (e.bound a))
    rw [card_insert_of_notMem (by simp [B,out]),six] at b
    omega
  obtain ⟨a,ha⟩ := Common.pick many
  obtain ⟨p,hp⟩ := Common.pick (show 4 ≤ C.card by omega)
  obtain ⟨b,hb⟩ := Common.pick (show 3 ≤ (B \ univ.map a).card by
    have t := le_card_sdiff (univ.map a) B
    rw [card_map,card_univ,Fintype.card_fin,six] at t
    omega)
  have am (i) := away _ (ha i)
  have bm (i) := (mem_sdiff.mp (hb i)).1
  have wa (i) : H.Adj w (a i) := (H.mem_neighborFinset _ _).mp (mem_inter.mp (ha i)).1
  have ap (i j) := link _ (am i) _ (hp j)
  have bp (i j) := link _ (bm i) _ (hp j)
  have ab (i j) : a i ≠ b j := fun eq => (mem_sdiff.mp (hb j)).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  have wb (i) : w ≠ b i := fun h => out (h ▸ (mem_sdiff.mp (bm i)).1)
  have wp (i) : w ≠ p i := fun h => out (h ▸ inc (hp i))
  have wa' (i) := (wa i).ne
  have ap' (i j) := (ap i j).ne
  have bp' (i j) := (bp i j).ne
  let f : Fin 10 → V := ![w,a 0,p 0,b 0,p 1,b 1,p 2,b 2,p 3,a 1]
  apply Fan.ring e.free f
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f,wa',wb,wp,ap',bp',ab,fun i => (wa' i).symm,
      fun i => (wb i).symm,fun i => (wp i).symm,fun i j => (ap' i j).symm,
      fun i j => (bp' i j).symm,fun i j => (ab i j).symm]
  intro i
  apply e.sub
  fin_cases i
  · exact wa 0
  · exact ap 0 0
  · exact (bp 0 0).symm
  · exact bp 0 1
  · exact (bp 1 1).symm
  · exact bp 1 2
  · exact (bp 2 2).symm
  · exact bp 2 3
  · exact (ap 1 3).symm
  · exact (wa 1).symm

theorem no_four (e : Example G H 6) {S : Finset V} (n : S.card = 10) (dense : 25 ≤ edges H S)
    {w : V} (out : w ∉ S) (many : 2 ≤ num H S w) {N} (p : Extension H S N 4) : False := by
  let A := S.filter fun x => (N x).card ≤ 4
  let C := S.filter fun x => 6 ≤ (N x).card
  have a : 4 ≤ A.card := p.many
  have inc : C ⊆ S := filter_subset _ _
  have bound (x) (hx : x ∈ S) : num H S x ≤ (N x).card := card_le_card (p.le x hx)
  have le (x) (hx : x ∈ S) :
      num H S x + (if (N x).card ≤ 4 then 1 else 0) ≤ 5 + (if 6 ≤ (N x).card then 1 else 0) := by
    have t := bound x hx
    have b := (mono_num H (S := S)).trans (e.bound x)
    split_ifs <;> omega
  have sum := sum_le_sum le
  rw [sum_add_distrib,sum_add_distrib,twice,sum_boole,sum_boole,sum_const,smul_eq_mul,n] at sum
  change 2 * edges H S + A.card ≤ 10*5 + C.card at sum
  obtain ⟨x,hx,dx⟩ := p.low
  have sub : C ⊆ N x := by
    intro y hy
    obtain ⟨s,t⟩ := mem_filter.mp hy
    exact p.hit _ hx _ s (by rintro rfl; omega) (by omega)
  have hi := card_le_card sub
  have c : C.card = 4 := by omega
  have eq := (sum_eq_sum_iff_of_le le).mp (by
    rw [sum_add_distrib,sum_add_distrib,twice,sum_boole,sum_boole,sum_const,smul_eq_mul,n]
    change 2 * edges H S + A.card = 10*5 + C.card
    omega)
  apply bipartite e n inc c _ out many
  intro z hz y hy
  obtain ⟨m,t⟩ := mem_sdiff.mp hz
  have k : ¬ 6 ≤ (N z).card := fun h => t (mem_filter.mpr ⟨m,h⟩)
  have u := eq z m
  have h := bound z m
  have d : 4 ≤ (N z).card ∧ (N z).card = num H S z := by split_ifs at u <;> omega
  have j := eq_of_subset_of_card_le (p.le z m) d.2.le
  have adj := p.hit z m y (inc hy) (by rintro rfl; contradiction)
    (by have := (mem_filter.mp hy).2; omega)
  rw [← j] at adj
  exact (H.mem_neighborFinset _ _).mp (mem_inter.mp adj).1

end C10Profile.Six
