import MathProofs.Erdos151.RamseyMissed113

/-! Four minimizing sixes cannot be the entire contribution in
§1015. The two missed columns would have to share a low six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104 Window94

variable {A : SimpleGraph V} {S N D L : Finset V}

set_option maxHeartbeats 1200000 in
private theorem rigid (h : Extension A S N D L)
    (seven : ¬ Minimum A S 10 [(7,33)]) (six : Minimum A S 10 [(6,41)])
    (few : (ties A S 6).card ≤ 4) :
    (S.filter fun v => (neighborsIn A S v).card = 6).card = 4 ∧
    (S.filter fun v => (neighborsIn A S v).card = 7).card = 10 ∧
    ∀ v ∈ S, 5 ≤ (neighborsIn A S v).card ∧
      ((neighborsIn A S v).card = 7 → rowsum A S v = 43) := by
  let d := fun v => (neighborsIn A S v).card
  obtain ⟨x,_,c,p,m,best⟩ := six
  simp only [List.mem_singleton,Prod.mk.injEq] at p
  have lo (v) (i : v ∈ S) : 94 + 10*d v ≤ score A S v := by
    have t := best v i
    rw [score,m,p.1,p.2] at t
    unfold d
    omega
  have no (v) (i : v ∈ S) (a : d v = 7) : 164 ≠ score A S v := by
    intro eq
    change (neighborsIn A S v).card = 7 at a
    refine seven ⟨v,i,33,by simp [a],?_,?_⟩
    · rw [score,a] at eq
      omega
    intro y j
    rw [a,← eq]
    have low : 94 + 10*(neighborsIn A S y).card ≤ score A S y := lo y j
    omega
  have even (v) : ∃ k, score A S v = 2*k := by
    obtain ⟨e,f⟩ := mass_even A (dual A S v)
    exact ⟨e + d v*d v,by rw [score,f,mul_add]⟩
  have line (v) (i : v ∈ S) :
      89 + 11*d v ≤ score A S v + (if d v = 6 ∧ 154 = score A S v then 1 else 0) := by
    obtain ⟨_,e⟩ := even v
    have := lo v i
    have := no v i
    have cap : d v ≤ 7 := h.core.deg i
    split <;> omega
  have total : ∑ v ∈ S, score A S v = 4004 := by
    have eq := sum_congr (s₁ := S) rfl (fun _ i => h.core.mass_split i)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.size,h.edges,rowsum_total] at eq
    unfold score
    rw [sum_add_distrib,← mul_sum]
    exact eq
  have degrees : ∑ v ∈ S, d v = 154 := h.edges
  have count : (S.filter fun v => d v = 6 ∧ 154 = score A S v).card = 4 := by
    have t := sum_le_sum line
    rw [sum_add_distrib,sum_const,smul_eq_mul,h.size,← mul_sum,degrees,
      sum_add_distrib,total,← card_filter] at t
    exact le_antisymm few (by omega)
  have equal := (sum_eq_sum_iff_of_le line).mp (by
    rw [sum_add_distrib,sum_const,smul_eq_mul,h.size,← mul_sum,degrees,
      sum_add_distrib,total,← card_filter,count]
    decide)
  have range (v) (i : v ∈ S) : 5 ≤ d v ∧ d v ≤ 7 ∧
      (d v = 6 → 154 = score A S v) ∧ (d v = 7 → 166 = score A S v) := by
    obtain ⟨_,e⟩ := even v
    have := lo v i
    have cap : d v ≤ 7 := h.core.deg i
    have u := equal v i
    split at u <;> omega
  have four : (S.filter fun v => d v = 6).card = 4 := by
    rw [← count]
    congr 1
    ext v
    simp only [mem_filter]
    exact ⟨fun ⟨i,a⟩ => ⟨i,a,(range v i).2.2.1 a⟩,fun ⟨i,a,_⟩ => ⟨i,a⟩⟩
  refine ⟨four,?_,?_⟩
  · have rate (v) (i : v ∈ S) :
        d v = 5 + (if d v = 6 then 1 else 0) + 2*(if d v = 7 then 1 else 0) := by
      have := range v i
      split_ifs <;> omega
    have u := sum_congr rfl rate
    rw [degrees,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,h.size,
      ← card_filter,four,← mul_sum,← card_filter] at u
    unfold d at u
    omega
  intro v i
  refine ⟨(range v i).1,fun a => ?_⟩
  have eq := (range v i).2.2.2 a
  rw [score,a] at eq
  have u := h.core.mass_split i
  rw [h.edges] at u
  omega

set_option maxHeartbeats 1600000 in
theorem five (h : Extension A S N D L)
    (seven : ¬ Minimum A S 10 [(7,33)]) (six : Minimum A S 10 [(6,41)]) :
    5 ≤ (ties A S 6).card := by
  by_contra! bad
  obtain ⟨four,ten,range⟩ := rigid h seven six (by omega)
  let d := fun v => (neighborsIn A S v).card
  let r := fun v => (neighborsIn A N v).card
  let B := L.filter fun v => d v = 7
  let U := L.filter fun v => d v = 6
  let T := S.filter fun v => r v = 1
  have cols : B ⊆ S := (filter_subset _ _).trans h.inside
  have miss (v) (i : v ∈ B) : r v = 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp i
    have c := h.column v (cols i)
    rw [ite_eq_left a] at c
    unfold d at b
    unfold r
    omega
  have balance : U.card + 2*B.card = 7 := by
    have each (v) (i : v ∈ L) :
        d v = 5 + (if d v = 6 then 1 else 0) + 2*(if d v = 7 then 1 else 0) := by
      have lo : 5 ≤ d v := (range v (h.inside i)).1
      have hi : d v ≤ 7 := h.core.deg (h.inside i)
      split_ifs <;> omega
    have u := sum_congr rfl each
    have eq : ∑ v ∈ L, d v = 42 := h.low_count.2
    rw [eq,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,h.low_count.1,
      ← card_filter,← mul_sum,← card_filter] at u
    unfold U B
    omega
  have bound : U.card ≤ 4 := (card_le_card (filter_subset_filter
    (fun v => d v = 6) h.inside)).trans four.le
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have edge {v w} (a : v ∈ B) (b : w ∈ B) (f : v ≠ w) : A.Adj v w :=
    h.missed_edge (cols a) (cols b) f (miss v a) (miss w b)
  have adj := edge i j ne
  have pair : B.card = 2 := by
    have sub : B ⊆ {x,y} := by
      intro v k
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      exact h.core.tf (cols k) (cols i) (cols j) (edge k i no.1) (edge k j no.2) adj
    have := card_le_card sub
    rw [card_pair_eq_two_iff.mpr ne] at this
    omega
  have three : U.card = 3 := by omega
  have count : T.card = 11 := by
    have each (v) (k : v ∈ S) :
        (if r v = 1 then 1 else 0) + (if v ∈ B then 1 else 0) =
        (if d v = 7 then 1 else 0) + (if v ∈ U then 1 else 0) := by
      have c : d v + r v + (if v ∈ L then 1 else 0) = 8 := h.column v k
      have hi : d v ≤ 7 := h.core.deg k
      simp only [B,U,mem_filter]
      by_cases mem : v ∈ L <;> simp only [mem,true_and,false_and,ite_true,ite_false] at c ⊢ <;>
        split_ifs <;> omega
    have a := sum_congr rfl each
    have sub : U ⊆ S := (filter_subset _ _).trans h.inside
    simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr cols,
      inter_eq_right.mpr sub,pair,three] at a
    change (S.filter fun v => d v = 7).card = 10 at ten
    unfold T
    omega
  -- Each missed column needs two of the three low sixes.
  have need (v) (k : v ∈ B) : 2 ≤ (neighborsIn A U v).card := by
    have degree : d v = 7 := (mem_filter.mp k).2
    have hits := h.private_bound (cols k) (miss v k) (T := T) (filter_subset _ _)
      (fun _ l => (mem_filter.mp l).2)
    have other : 1 ≤ (neighborsIn A B v).card := by
      apply card_pos.mpr
      by_cases f : v = x
      · subst v
        exact ⟨y,mem_neighbors.mpr ⟨j,adj⟩⟩
      exact ⟨x,mem_neighbors.mpr ⟨i,edge k i f⟩⟩
    have each (w) (l : w ∈ neighborsIn A S v) :
        5 + 2*(if w ∈ T then 1 else 0) + 2*(if w ∈ B then 1 else 0) ≤
          d w + (if w ∈ U then 1 else 0) := by
      have s := (mem_neighbors.mp l).1
      have c : d w + r w + (if w ∈ L then 1 else 0) = 8 := h.column w s
      have lo : 5 ≤ d w := (range w s).1
      simp only [T,B,U,mem_filter,s,true_and]
      by_cases mem : w ∈ L <;> simp only [mem,true_and,false_and,ite_true,ite_false] at c ⊢ <;>
        split_ifs <;> omega
    have tally (F : Finset V) (sub : F ⊆ S) :
        (∑ w ∈ neighborsIn A S v, if w ∈ F then 1 else 0) = (neighborsIn A F v).card := by
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter,mem_neighbors]
      exact ⟨fun ⟨⟨_,e⟩,m⟩ => ⟨m,e⟩,fun ⟨m,e⟩ => ⟨⟨sub m,e⟩,m⟩⟩
    have total : (∑ w ∈ neighborsIn A S v, d w) = 43 := (range v (cols k)).2 degree
    have u := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      ← mul_sum,← mul_sum,tally T (filter_subset _ _),tally B cols,
      tally U ((filter_subset _ _).trans h.inside),total] at u
    unfold d at degree
    omega
  have dis : Disjoint (neighborsIn A U x) (neighborsIn A U y) := by
    apply disjoint_left.mpr
    intro v a b
    have sub : U ⊆ S := (filter_subset _ _).trans h.inside
    exact h.core.tf (cols i) (cols j) (sub (mem_neighbors.mp a).1)
      adj (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have sum := card_le_card (show neighborsIn A U x ∪ neighborsIn A U y ⊆ U from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis,three] at sum
  have := need x i
  have := need y j
  omega

theorem select113 (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (h : Extension A S N D L) :
    Minimum A S 10 (strictEarly ++ strictLate) ∨ Minimum A S 10 [(7,33)] ∨
      (5 ≤ (ties A S 6).card ∧ Minimum A S 10 [(6,41)]) := by
  rcases select floors h.core h.size h.edges with a|b|⟨_,c⟩
  · exact .inl a
  · exact .inr (.inl b)
  by_cases yes : Minimum A S 10 [(7,33)]
  · exact .inr (.inl yes)
  exact .inr (.inr ⟨five h yes c,c⟩)

def FiveSixes : Prop :=
  ∀ {A : SimpleGraph V} {S N D L : Finset V}, Extension A S N D L →
    5 ≤ (ties A S 6).card → ¬ Minimum A S 10 [(6,41)]

theorem impossible113 (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x)
    (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (first : Exclude strictEarly) (last : Exclude strictLate)
    (seven : Exclude [(7,33)]) (six : FiveSixes) : False := by
  apply impossible112 h m d need floors first last seven
  intro G T R C B extn _ at41
  exact six extn (five extn (seven extn) at41) at41

end Erdos151.Quiet111
