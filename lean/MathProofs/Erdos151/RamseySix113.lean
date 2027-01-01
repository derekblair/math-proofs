import MathProofs.Erdos151.RamseyFive113

/-! If there are exactly five minimizing sixes, the total slack is
one. A single six with row sum 35 is impossible by parity inside
the sixes. The alternative is a four giving the cut 21/51. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104 Window94

variable {A : SimpleGraph V} {S N D L : Finset V}

/-- When the degrees are 5, 6, 7, the sum of neighbor degrees at
the sixes is even. The terms of degree 6 occur with even multiplicity
because the mass of the induced subgraph is even. -/
theorem six_parity (bounds : ∀ v ∈ S, 5 ≤ (neighborsIn A S v).card ∧
    (neighborsIn A S v).card ≤ 7) :
    ∃ k, (∑ v ∈ S.filter (fun v => (neighborsIn A S v).card = 6), rowsum A S v) = 2*k := by
  let d := fun v => (neighborsIn A S v).card
  let U := S.filter fun v => d v = 6
  let half := fun w => if d w = 5 then 3 else 4
  have each (v) (i : v ∈ U) :
      rowsum A S v + (neighborsIn A U v).card + 6 =
        2*(∑ w ∈ neighborsIn A S v, half w) := by
    have line (w) (j : w ∈ neighborsIn A S v) :
        d w + (if d w = 6 then 1 else 0) + 1 = 2 * half w := by
      have lo : 5 ≤ d w := (bounds w (mem_neighbors.mp j).1).1
      have hi : d w ≤ 7 := (bounds w (mem_neighbors.mp j).1).2
      unfold half
      split_ifs <;> omega
    have eq : (neighborsIn A S v).filter (fun w => d w = 6) = neighborsIn A U v := by
      ext w
      simp only [U,mem_filter,mem_neighbors]
      tauto
    have t := sum_congr rfl line
    have deg : (neighborsIn A S v).card = 6 := (mem_filter.mp i).2
    rw [sum_add_distrib,sum_add_distrib,← card_filter,eq,sum_const,smul_eq_mul,
      deg,← mul_sum] at t
    exact t
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,← mass,sum_const,smul_eq_mul,← mul_sum] at total
  obtain ⟨_,eq⟩ := mass_even A U
  change ∃ k, (∑ v ∈ U, rowsum A S v) = 2*k
  refine ⟨(∑ v ∈ U, rowsum A S v) / 2,by omega⟩

set_option maxHeartbeats 1600000 in
theorem six (h : Extension A S N D L)
    (seven : ¬ Minimum A S 10 [(7,33)]) (four : ¬ Minimum A S 10 [(4,51)])
    (at41 : Minimum A S 10 [(6,41)]) : 6 ≤ (ties A S 6).card := by
  by_contra! bad
  have five := five h seven at41
  let d := fun v => (neighborsIn A S v).card
  let credit := fun v => if d v = 6 ∧ 154 = score A S v then 1 else 0
  let slack := fun v => score A S v + credit v - (89 + 11*d v)
  obtain ⟨x,_,c,p,m,best⟩ := at41
  simp only [List.mem_singleton,Prod.mk.injEq] at p
  have lo (v) (i : v ∈ S) : 94 + 10*d v ≤ score A S v := by
    have t := best v i
    rw [score,m,p.1,p.2] at t
    unfold d
    omega
  have avoid (v) (i : v ∈ S) {a b : ℕ} (f : d v = a)
      (eq : 94 + 10*a = 2*b + 2*(a*a)) (no : ¬ Minimum A S 10 [(a,b)]) :
      94 + 10*a ≠ score A S v := by
    intro hit
    change (neighborsIn A S v).card = a at f
    refine no ⟨v,i,b,by simp [f],?_,?_⟩
    · rw [score,f] at hit
      omega
    intro y j
    rw [f,← hit]
    have low : 94 + 10*(neighborsIn A S y).card ≤ score A S y := lo y j
    omega
  have even (v) : ∃ k, score A S v = 2*k := by
    obtain ⟨e,f⟩ := mass_even A (dual A S v)
    exact ⟨e + d v*d v,by rw [score,f,mul_add]⟩
  have line (v) (i : v ∈ S) :
      slack v + (89 + 11*d v) = score A S v + credit v := by
    apply Nat.sub_add_cancel
    obtain ⟨_,e⟩ := even v
    have := lo v i
    have no : d v = 7 → 164 ≠ score A S v := fun f => avoid v i (b := 33) f rfl seven
    have cap : d v ≤ 7 := h.core.deg i
    unfold credit
    split <;> omega
  have total : ∑ v ∈ S, score A S v = 4004 := by
    have eq := sum_congr (s₁ := S) rfl (fun _ i => h.core.mass_split i)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.size,h.edges,rowsum_total] at eq
    unfold score
    rw [sum_add_distrib,← mul_sum]
    exact eq
  have degrees : ∑ v ∈ S, d v = 154 := h.edges
  have count : ∑ v ∈ S, credit v = 5 := by
    unfold credit
    rw [← card_filter]
    change (ties A S 6).card = 5
    omega
  have unit : ∑ v ∈ S, slack v = 1 := by
    have t := sum_congr rfl line
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      h.size,← mul_sum,degrees,total,count] at t
    omega
  have range (v) (i : v ∈ S) :
      5 ≤ d v ∧ (d v ≠ 6 → slack v = 0) ∧
        (d v = 6 → slack v + rowsum A S v = 36) := by
    have small := single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) i
    rw [unit] at small
    obtain ⟨_,e⟩ := even v
    have := lo v i
    have t := line v i
    have no : d v = 4 → 134 ≠ score A S v := fun f => avoid v i (b := 51) f rfl four
    have cap : d v ≤ 7 := h.core.deg i
    unfold credit at t
    refine ⟨?_,?_,?_⟩
    · split at t <;> omega
    · intro ne
      split at t <;> omega
    intro f
    have a := h.core.mass_split i
    rw [h.edges] at a
    have b : score A S v = mass A (dual A S v) + 2*(6*6) := by
      change (neighborsIn A S v).card = 6 at f
      rw [score,f]
    split at t <;> omega
  let U := S.filter fun v => d v = 6
  have all : ∑ v ∈ U, slack v = 1 := by
    unfold U
    rw [sum_filter,← unit]
    refine sum_congr rfl fun v i => ?_
    split
    · rfl
    next ne => exact ((range v i).2.1 ne).symm
  have rows := sum_congr (s₁ := U) rfl fun v i =>
    (range v (mem_filter.mp i).1).2.2 (mem_filter.mp i).2
  rw [sum_add_distrib,all,sum_const,smul_eq_mul] at rows
  obtain ⟨k,evenSum⟩ := six_parity (A := A) (S := S) fun v i =>
    ⟨(range v i).1,h.core.deg i⟩
  change (∑ v ∈ U, rowsum A S v) = 2*k at evenSum
  omega

theorem selectSix113 (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (h : Extension A S N D L) :
    Minimum A S 10 (strictEarly ++ strictLate) ∨ Minimum A S 10 [(7,33)] ∨
      Minimum A S 10 [(4,51)] ∨ (6 ≤ (ties A S 6).card ∧ Minimum A S 10 [(6,41)]) := by
  rcases select113 floors h with a|b|⟨_,c⟩
  · exact .inl a
  · exact .inr (.inl b)
  by_cases yes : Minimum A S 10 [(7,33)]
  · exact .inr (.inl yes)
  by_cases hit : Minimum A S 10 [(4,51)]
  · exact .inr (.inr (.inl hit))
  exact .inr (.inr (.inr ⟨six h yes hit c,c⟩))

def SixSixes : Prop :=
  ∀ {A : SimpleGraph V} {S N D L : Finset V}, Extension A S N D L →
    6 ≤ (ties A S 6).card → ¬ Minimum A S 10 [(6,41)]

theorem five_of_six (seven : Exclude [(7,33)]) (four : Exclude [(4,51)])
    (test : SixSixes) : FiveSixes := by
  intro G T R C B extn _ at41
  exact test extn (six extn (seven extn) (four extn) at41) at41

theorem impossibleSix113 (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x)
    (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (first : Exclude strictEarly) (last : Exclude strictLate)
    (seven : Exclude [(7,33)]) (four : Exclude [(4,51)]) (test : SixSixes) : False :=
  impossible113 h m d need floors first last seven (five_of_six seven four test)

end Erdos151.Quiet111
