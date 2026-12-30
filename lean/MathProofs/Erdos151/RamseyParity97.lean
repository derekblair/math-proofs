import MathProofs.Erdos151.RamseyPriority96

/-! An odd vertex set has a vertex of even degree with even neighbor
degree sum. At a minimum of 80 attained only on fives, this vertex
forces a positive surplus. Two further minima survive every first cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open Window94

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

/-- Otherwise the vertices of even degree form an odd set in which
every internal degree is odd. -/
theorem even_row (G : SimpleGraph V) (odd : S.card % 2 = 1) :
    ∃ v ∈ S, (neighborsIn G S v).card % 2 = 0 ∧ rowsum G S v % 2 = 0 := by
  let d := fun v => (neighborsIn G S v).card
  let E := S.filter fun v => d v % 2 = 0
  have count (T : Finset V) :
      (∑ v ∈ T, d v) + (T.filter fun v => d v % 2 = 0).card =
        T.card + 2*(∑ v ∈ T, d v / 2) := by
    have line (v : V) (_ : v ∈ T) :
        d v + (if d v % 2 = 0 then 1 else 0) = 1 + 2*(d v / 2) := by
      split <;> omega
    have t := sum_congr (s₁ := T) rfl line
    rwa [sum_add_distrib,← card_filter,sum_add_distrib,sum_const,smul_eq_mul,
      mul_one,← mul_sum] at t
  have total : mass G S + E.card = S.card + 2*(∑ v ∈ S, d v / 2) := count S
  by_contra! none
  have internal (v : V) (i : v ∈ E) :
      (neighborsIn G E v).card = 1 + 2*((neighborsIn G E v).card / 2) := by
    obtain ⟨j,even⟩ := mem_filter.mp i
    have off := none v j even
    have same : ((neighborsIn G S v).filter fun w => d w % 2 = 0) =
        neighborsIn G E v := by
      ext w
      simp only [E,mem_filter,mem_neighbors]
      tauto
    have t := count (neighborsIn G S v)
    rw [same] at t
    change rowsum G S v + (neighborsIn G E v).card = d v + _ at t
    omega
  have t := sum_congr (s₁ := E) rfl internal
  rw [← mass,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at t
  obtain ⟨_,e⟩ := mass_even G S
  obtain ⟨_,f⟩ := mass_even G E
  omega

omit [Fintype V] in
theorem Priority.floor40 (p : Priority G S 5 40) {w : V} (j : w ∈ S) :
    10*(neighborsIn G S w).card + 80 ≤ score G S w := by
  obtain ⟨v,_,c,k,e,best⟩ := p.1
  simp only [List.mem_singleton,Prod.mk.injEq] at k
  obtain ⟨degree,rfl⟩ := k
  have t := best w j
  rw [score,degree,e] at t
  omega

omit [Fintype V] in
theorem Priority.five40 (p : Priority G S 5 40) {w : V} (j : w ∈ S)
    (at80 : atScore G S 80 w) : (neighborsIn G S w).card = 5 := by
  have least : leastAt G S w := by
    intro v i
    have := p.floor40 i
    unfold atScore at at80
    omega
  exact le_antisymm (p.2 w j least).2 (p.2 w j least).1

theorem Priority.surplus40 (p : Priority G S 5 40) (h : Thin G S 7)
    (n : S.card = 25) (m : mass G S = 136) :
    2 ≤ ∑ v ∈ S, surplus G S v := by
  obtain ⟨v,i,even,row⟩ := even_row G (S := S) (by omega)
  have low := p.floor40 i
  have ne : ¬ atScore G S 80 v := by
    intro a
    have := p.five40 i a
    omega
  have square : ((neighborsIn G S v).card * (neighborsIn G S v).card) % 2 = 0 := by
    rw [Nat.mul_mod,even]
  have splitMass := h.mass_split i
  refine le_trans ?_ (single_le_sum (f := surplus G S) (fun _ _ => Nat.zero_le _) i)
  unfold surplus
  unfold atScore at ne
  unfold score at ne low ⊢
  omega

theorem Priority.six40 (p : Priority G S 5 40) (h : Thin G S 7)
    (n : S.card = 25) (m : mass G S = 136) :
    6 ≤ (S.filter (fun w => atScore G S 80 w)).card := by
  have high : High G S := by
    apply high_of_minimum h n m
    obtain ⟨v,i,c,k,e,best⟩ := p.1
    simp only [List.mem_singleton,Prod.mk.injEq] at k
    obtain ⟨degree,rfl⟩ := k
    exact ⟨v,i,40,by rw [degree]; decide,e,best⟩
  have none : (S.filter (atScore G S 78)).card = 0 := by
    by_contra nz
    obtain ⟨w,j⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    obtain ⟨i,a⟩ := mem_filter.mp j
    have := p.floor40 i
    unfold atScore at a
    omega
  have b := high.balance
  rw [none] at b
  have := p.surplus40 h n m
  omega

/-- There is a choice of root with two mutually nonadjacent
minima outside its closed neighborhood. -/
theorem Priority.triple40 (p : Priority G S 5 40) (h : Thin G S 7)
    (n : S.card = 25) (m : mass G S = 136) :
    ∃ T ⊆ S.filter (fun w => atScore G S 80 w), T.card = 3 ∧ Independent G T :=
  triple_of_six (h.restrict (filter_subset _ _)).tf (p.six40 h n m)

/-- A minimum sees degree sum 28. Four neighboring minima would
contribute only 20 and the remaining neighbor at most seven. -/
theorem Priority.others40 (p : Priority G S 5 40) (h : Thin G S 7)
    (n : S.card = 25) (m : mass G S = 136) {v : V} (i : v ∈ S)
    (at80 : atScore G S 80 v) :
    2 ≤ ((dual G S v).filter (fun w => atScore G S 80 w)).card := by
  let M := S.filter (fun w => atScore G S 80 w)
  have many : 6 ≤ M.card := p.six40 h n m
  have parts := dual_size (G := G) (show v ∈ M from mem_filter.mpr ⟨i,at80⟩)
  have left : dual G M v = (dual G S v).filter (fun w => atScore G S 80 w) := by
    ext w
    simp only [M,mem_dual,mem_filter]
    tauto
  have right : neighborsIn G M v = (neighborsIn G S v).filter (fun w => atScore G S 80 w) := by
    ext w
    simp only [M,mem_neighbors,mem_filter]
    tauto
  rw [left,right] at parts
  have line (w : V) (j : w ∈ neighborsIn G S v) :
      (neighborsIn G S w).card + 2*(if atScore G S 80 w then 1 else 0) ≤ 7 := by
    have k := (mem_neighbors.mp j).1
    split
    next a => have := p.five40 k a; omega
    simpa using h.deg k
  have t := sum_le_sum line
  rw [sum_add_distrib,← rowsum,← mul_sum,← card_filter,sum_const,smul_eq_mul] at t
  have d := p.five40 i at80
  have splitMass := h.mass_split i
  unfold atScore score at at80
  rw [d] at at80 t
  omega

end Erdos151.Window96
