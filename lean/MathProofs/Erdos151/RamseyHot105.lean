import MathProofs.Erdos151.RamseyHot104
import MathProofs.Erdos151.RamseyClasses
import MathProofs.Erdos151.RamseyShortDual
import MathProofs.Erdos151.RamseyFullPartners

/-! A good six needs at least eleven contacts with the doubles.
Its four private vertices cannot all see just two doubles when
the graph on the doubles has only two edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Hot105
open Frozen Parity104 Hot104

variable {A : SimpleGraph V} {L : V → Label} {a b : Fin 6}

/-- The slope-nine pair bounds restricted to restorations of order at least 25. -/
def Floors (A : SimpleGraph V) (L : V → Label) (a : Fin 6) : Prop :=
  ∀ b, b ≠ a →
    let S := Frozen.inside L (univ \ {b,a})
    let n := S.card + 4
    25 ≤ n → 18*n + 2 ≤ mass A S + 2*(∑ x ∈ S, (L x).card) + 320

private theorem outside (L : V → Label) (b a : Fin 6) :
    Frozen.inside L (univ \ {b,a}) = univ \ (row L b ∪ row L a) := by
  ext x
  rw [mem_inside,mem_sdiff,mem_union]
  simp only [row,mem_filter,mem_univ,true_and]
  constructor
  · intro sub hit
    rcases hit with i|j
    · exact (mem_sdiff.mp (sub i)).2 (mem_insert_self _ _)
    exact (mem_sdiff.mp (sub j)).2 (by simp)
  intro miss z i
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact miss (.inl i)
  exact miss (.inr i)

private theorem union_bound (h : Rows A L) (b a : Fin 6) :
    mass A (row L b ∪ row L a) ≤ 2*links A (row L a) (row L b) := by
  let R := row L b \ row L a
  have sub : R ⊆ row L b := sdiff_subset
  have cross := links_mono (G := A) (U := row L a) sub
  rw [links_flip A (row L b)] at cross
  have eq : R ∪ row L a = row L b ∪ row L a := by
    ext z
    simp only [R,mem_union,mem_sdiff]
    tauto
  have zero : mass A R = 0 := links_independent ((h.row_ind b).subset sub)
  have none : mass A (row L a) = 0 := links_independent (h.row_ind a)
  rw [← eq,links_join (show Disjoint R (row L a) from sdiff_disjoint),zero,none]
  omega

set_option maxHeartbeats 800000 in
private theorem transfer (h : Rows A L) (m : mass A univ = 264)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (b a : Fin 6) (k : ℕ)
    (low : let T := Frozen.inside L (univ \ {b,a})
           18*(T.card + 4) + 2*k ≤ mass A T + 2*(∑ x ∈ T, (L x).card) + 320) :
    10 + k ≤ links A (row L a) (row L b) := by
  let U := row L b ∪ row L a
  have cost (z) (i : z ∈ U) : deg A z + (L z).card = 9 := by
    have pos : (L z).Nonempty := (mem_union.mp i).elim
      (fun j => ⟨b,(mem_filter.mp j).2⟩) (fun j => ⟨a,(mem_filter.mp j).2⟩)
    have := card_pos.mpr pos
    have := paid z
    omega
  have total := sum_congr rfl cost
  rw [sum_add_distrib,sum_const,smul_eq_mul] at total
  change links A U univ + (∑ x ∈ U, (L x).card) = U.card*9 at total
  have count := sum_sdiff (f := fun z => (L z).card) (subset_univ U)
  rw [s] at count
  change (∑ x ∈ univ \ U, (L x).card) + (∑ x ∈ U, (L x).card) = 40 at count
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have cut := links_join (G := A) dis
  have degrees := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset (subset_univ U),m] at cut
  rw [sdiff_union_of_subset (subset_univ U),links_flip A U (univ \ U),links_self] at degrees
  have cap := union_bound h b a
  dsimp only at low
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at low
  have size := card_le_card (subset_univ U)
  rw [card_univ,Fintype.card_fin] at size
  change mass A U ≤ 2*links A (row L a) (row L b) at cap
  change 18*(34 - U.card + 4) + 2*k ≤
    mass A (univ \ U) + 2*(∑ x ∈ univ \ U, (L x).card) + 320 at low
  omega

private theorem short_union (h : Rows A L) (six : (row L a).card = 6)
    (met : ∀ b, 8 ≤ (row L b).card → a ∈ (row L b).biUnion L) (b : Fin 6) :
    (row L b ∪ row L a).card ≤ 13 := by
  let U := row L b ∪ row L a
  have size : U.card ≤ 13 := by
    have upper := h.thin.cap _ (subset_univ _) (h.row_ind b)
    have count := card_union_add_card_inter (row L b) (row L a)
    unfold U
    by_cases big : 8 ≤ (row L b).card
    · obtain ⟨x,i,j⟩ := mem_biUnion.mp (met b big)
      have := card_pos.mpr (show (row L b ∩ row L a).Nonempty from
        ⟨x,mem_inter.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j⟩⟩⟩)
      omega
    omega
  exact size

set_option maxHeartbeats 800000 in
theorem pair_bound (h : Rows A L) (m : mass A univ = 264)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (six : (row L a).card = 6) (met : ∀ b, 8 ≤ (row L b).card → a ∈ (row L b).biUnion L)
    (floor : Floors A L a) (ne : b ≠ a) :
    11 ≤ links A (row L a) (row L b) := by
  have size := short_union h six met b
  apply transfer h m s paid b a 1
  apply floor b ne
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

private theorem contacts (A : SimpleGraph V) (small : ∀ x, (L x).card ≤ 2)
    (U : Finset V) :
    (∑ i, links A U (row L i)) + links A U (blank L) =
      links A U univ + links A U (twice L) := by
  have rowContacts : (∑ i, links A U (row L i)) =
      ∑ x ∈ U, ∑ y ∈ neighborsIn A univ x, (L y).card := by
    unfold links
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have eq (i) : neighborsIn A (row L i) x =
        (neighborsIn A univ x).filter fun y => i ∈ L y := by
      ext y
      simp only [mem_neighbors,row,mem_filter,mem_univ,true_and,and_comm]
    simp only [eq,card_filter]
    rw [sum_comm]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [rowContacts]
  unfold links
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have each (v) (_ : v ∈ neighborsIn A univ z) :
      (L v).card + (if v ∈ blank L then 1 else 0) = 1 + if v ∈ twice L then 1 else 0 := by
    have := small v
    simp only [blank,twice,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have eq (S : Finset V) :
      (neighborsIn A univ z).filter (· ∈ S) = neighborsIn A S z := by
    ext v
    simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,eq,eq,sum_const,
    smul_eq_mul,mul_one] at total
  exact total

private theorem split_row (small : ∀ x, (L x).card ≤ 2) (a : Fin 6) :
    group L a ∪ through L a = row L a ∧ Disjoint (group L a) (through L a) := by
  constructor
  · ext x
    simp only [through,group,twice,row,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro (p|p)
      · rw [p]; simp
      exact p.2
    intro m
    by_cases b : (L x).card = 2
    · exact .inr ⟨b,m⟩
    exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by
      rw [card_singleton]; have := small x; omega)).symm
  apply disjoint_left.mpr
  intro x p q
  have t := (mem_filter.mp (mem_filter.mp q).1).2
  rw [(mem_filter.mp p).2,card_singleton] at t
  omega

theorem double_mass (A : SimpleGraph V) (small : ∀ x, (L x).card ≤ 2) :
    total A L = mass A (twice L) := by
  have w (x) : weight L x = if (L x).card = 2 then 1 else 0 := by
    have := small x
    unfold weight
    split <;> omega
  have per (x) : ∑ y ∈ neighborsIn A univ x, weight L y =
      (neighborsIn A (twice L) x).card := by
    simp only [w,← card_filter,neighborsIn,twice,filter_filter,and_comm]
  unfold total mass
  simp only [← mul_sum,per]
  rw [twice,sum_filter]
  exact sum_congr rfl fun x _ => by rw [w]; split <;> simp

theorem load_twice (small : ∀ x, (L x).card ≤ 2)
    (paid : ∀ x, deg A x + max 1 (L x).card = 9) (U : Finset V) :
    (∑ x ∈ U, load A x) = links A U (twice L) := by
  apply sum_congr rfl
  intro x _
  have w (y) : Parity103.loss A y = if (L y).card = 2 then 1 else 0 := by
    have := small y
    have := paid y
    change 8 - deg A y = _
    split <;> omega
  simp only [load,w,← card_filter,neighborsIn,twice,filter_filter,and_comm]

private theorem cut_mass {D U : Finset V} (sub : U ⊆ D) (ind : Independent A U) :
    2*links A U D ≤ mass A D := by
  have dis : Disjoint (D \ U) U := sdiff_disjoint
  have split := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset sub,links_independent ind,links_flip A U (D \ U)] at split
  have count := links_join (G := A) dis
  rw [sdiff_union_of_subset sub] at count
  omega

set_option maxHeartbeats 800000 in
private theorem demand_load (h : Rows A L)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (six : (row L a).card = 6) (k : ℕ)
    (demand : 44+k ≤ ∑ b ∈ univ.erase a, links A (row L a) (row L b)) :
    2*k ≤ 2*(∑ x ∈ group L a, load A x) + total A L := by
  have few := Hot104.small t p s
  have full := h.private_full p a
  obtain ⟨eq,dis⟩ := split_row few a
  have two : (through L a).card = 2 := by
    rw [← eq,card_union_of_disjoint dis,full] at six
    omega
  have balance := contacts A few (row L a)
  rw [← add_sum_erase _ _ (mem_univ a),links_independent (h.row_ind a)] at balance
  have bound := sum_le_sum (s := group L a) fun z _ => h.thin.deg (mem_univ z)
  rw [sum_const,smul_eq_mul,full] at bound
  change links A (group L a) univ ≤ 4*8 at bound
  have limit := sum_le_sum (s := through L a) fun z i =>
    show (neighborsIn A univ z).card ≤ 7 by
      have := h.degree z
      have := (mem_filter.mp (mem_filter.mp i).1).2
      omega
  rw [sum_const,smul_eq_mul,two] at limit
  change links A (through L a) univ ≤ 2*7 at limit
  have hit := sum_le_sum (s := blank L) fun _ i => h.contact i full
  rw [sum_const,smul_eq_mul,t] at hit
  change 2*1 ≤ links A (blank L) (group L a) at hit
  rw [links_flip] at hit
  have sub : through L a ⊆ row L a :=
    fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2⟩
  have internal := cut_mass (show through L a ⊆ twice L from filter_subset _ _)
    ((h.row_ind a).subset sub)
  have split (S) : links A (row L a) S =
      links A (group L a) S + links A (through L a) S := by rw [← eq,links_add dis]
  rw [split (blank L),split univ,split (twice L)] at balance
  rw [load_twice few paid,double_mass A few]
  omega

set_option maxHeartbeats 800000 in
theorem private_load (h : Rows A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (six : (row L a).card = 6) (met : ∀ b, 8 ≤ (row L b).card → a ∈ (row L b).biUnion L)
    (floor : Floors A L a) :
    22 ≤ 2*(∑ x ∈ group L a, load A x) + total A L := by
  have demand := sum_le_sum (s := univ.erase a) fun b i =>
    pair_bound h m s paid six met floor (mem_erase.mp i).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at demand
  exact demand_load h t p s paid six 11 demand

theorem no_rigid (h : Rows A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (six : (row L a).card = 6) (met : ∀ b, 8 ≤ (row L b).card → a ∈ (row L b).biUnion L)
    (floor : Floors A L a) (rigid : Rigid A L) : False := by
  have low := private_load h m t p s paid six met floor
  have each (x) (i : x ∈ group L a) : load A x = 2 := by
    have d := paid x
    rw [(mem_filter.mp i).2,card_singleton] at d
    exact (rigid.2.2 x (by omega)).2
  rw [sum_congr rfl each,sum_const,smul_eq_mul,h.private_full p a,rigid.1] at low
  omega

/-- The additional order-26 floor from the endpoint test. -/
def Floor26 (A : SimpleGraph V) (L : V → Label) : Prop :=
  ∀ a b, b ≠ a → (row L a).card = 6 →
    (Frozen.inside L (univ \ {b,a})).card + 4 = 26 →
    152 ≤ mass A (Frozen.inside L (univ \ {b,a})) +
      2 * (∑ x ∈ Frozen.inside L (univ \ {b,a}), (L x).card)

def Good (A : SimpleGraph V) (L : V → Label) (a : Fin 6) : Prop :=
  (row L a).card = 6 ∧ (∀ b, 8 ≤ (row L b).card → a ∈ (row L b).biUnion L) ∧
    Floors A L a

private theorem overlap (h : Rows A L) (p : (once L).card = 24)
    (small : ∀ x, (L x).card ≤ 2) (ne : b ≠ a) :
    (row L b ∩ row L a).card ≤ 1 := by
  have lab (x) (i : x ∈ row L b ∩ row L a) : L x = {b,a} := by
    obtain ⟨u,v⟩ := mem_inter.mp i
    have sub : ({b,a} : Label) ⊆ L x :=
      insert_subset (mem_filter.mp u).2 (singleton_subset_iff.mpr (mem_filter.mp v).2)
    exact (eq_of_subset_of_card_le sub (by rw [card_pair_eq_two_iff.mpr ne]; exact small x)).symm
  apply card_le_one_iff.mpr
  intro x y i j
  by_contra diff
  have two : (L x).card = 2 := by rw [lab x i,card_pair_eq_two_iff.mpr ne]
  have bad := h.duplicate diff ((lab x i).trans (lab y j).symm) two
    (show b ∈ L x by rw [lab x i]; simp)
  rw [h.private_full p b] at bad
  omega

private theorem intersections (h : Rows A L) (p : (once L).card = 24)
    (small : ∀ x, (L x).card ≤ 2) (six : (row L a).card = 6) :
    (∑ b ∈ univ.erase a, (row L b ∩ row L a).card) = 2 := by
  have all : (∑ b, (row L b ∩ row L a).card) = ∑ x ∈ row L a, (L x).card := by
    have eq (b) : row L b ∩ row L a = (row L a).filter (fun x => b ∈ L x) := by
      ext x
      simp only [row,mem_filter,mem_inter,mem_univ,true_and,and_comm]
    simp only [eq,card_filter]
    rw [sum_comm]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [← add_sum_erase _ _ (mem_univ a),inter_self,six] at all
  obtain ⟨eq,dis⟩ := split_row small a
  have one (x) (i : x ∈ group L a) : (L x).card = 1 := by
    rw [(mem_filter.mp i).2,card_singleton]
  have two (x) (i : x ∈ through L a) : (L x).card = 2 :=
    (mem_filter.mp (mem_filter.mp i).1).2
  have size : (through L a).card = 2 := by
    rw [← eq,card_union_of_disjoint dis,h.private_full p a] at six
    omega
  have total : (∑ x ∈ row L a, (L x).card) = 8 := by
    rw [← eq,sum_union dis,sum_congr rfl one,sum_congr rfl two,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,h.private_full p a,size]
  omega

set_option maxHeartbeats 800000 in
/-- Five unions have sizes between eleven and thirteen summing to 62.
At least one has size twelve, so the corresponding restoration has order 26. -/
theorem order26 (h : Rows A L) (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (long : ∀ i, 6 ≤ (row L i).card) (g : Good A L a) :
    ∃ b ∈ univ.erase a, (Frozen.inside L (univ \ {b,a})).card + 4 = 26 := by
  have small := Hot104.small t p s
  have six := g.1
  have inter := intersections h p small six
  have rest := Frozen.sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a),six,s] at rest
  by_contra! no
  have line (b) (i : b ∈ univ.erase a) :
      (row L b).card = (row L b ∩ row L a).card + 5 +
        2*(if (row L b ∪ row L a).card = 13 then 1 else 0) := by
    have size := short_union h six g.2.1 b
    have cap := overlap h p small (mem_erase.mp i).1
    have count := card_union_add_card_inter (row L b) (row L a)
    have miss := no b i
    rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at miss
    have := long b
    split <;> omega
  have all := sum_congr rfl line
  rw [sum_add_distrib,sum_add_distrib,inter,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,← mul_sum] at all
  omega

theorem charged (h : Rows A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (long : ∀ i, 6 ≤ (row L i).card) (floor : Floor26 A L) (g : Good A L a) :
    24 ≤ 2*(∑ x ∈ group L a, load A x) + total A L := by
  obtain ⟨b,i,size⟩ := order26 h t p s long g
  have extra : 12 ≤ links A (row L a) (row L b) := by
    apply transfer h m s paid b a 2
    have := floor a b (mem_erase.mp i).1 g.1 size
    dsimp only
    omega
  have line (c) (j : c ∈ univ.erase a) : 11 ≤ links A (row L a) (row L c) :=
    pair_bound h m s paid g.1 g.2.1 g.2.2 (mem_erase.mp j).1
  have demand := sum_lt_sum line ⟨b,i,extra⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at demand
  exact demand_load h t p s paid g.1 12 demand

def Many (A : SimpleGraph V) (L : V → Label) : Prop :=
  ∃ a b : Fin 6, a ≠ b ∧ Good A L a ∧ Good A L b ∧
    let U := univ \ (twice L ∪ (group L a ∪ group L b))
    U.card = 18 ∧ (∀ x ∈ U, deg A x = 8) ∧ (∑ x ∈ U, load A x) ≤ 32 ∧
      4 ≤ 2*(U.filter fun x => mass A (dual A univ x) = 136).card +
        (U.filter fun x => mass A (dual A univ x) = 138).card

set_option maxHeartbeats 1200000 in
theorem many (h : Rows A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (long : ∀ i, 6 ≤ (row L i).card) (floor : Floor26 A L)
    (ne : a ≠ b) (ga : Good A L a) (gb : Good A L b) : Many A L := by
  have small := Hot104.small t p s
  have cover : univ = blank L ∪ twice L ∪ once L := by
    ext z
    have := small z
    simp only [mem_union,mem_once,blank,twice,mem_filter,mem_univ,true_and,true_iff]
    omega
  have size : (twice L).card = 8 := by
    have eq := congrArg card cover
    rw [card_union_of_disjoint (Frozen.parts L).2,card_union_of_disjoint (Frozen.parts L).1,
      t,p,card_univ,Fintype.card_fin] at eq
    omega
  let T := twice L ∪ (group L a ∪ group L b)
  let U := univ \ T
  have inc (c : Fin 6) : group L c ⊆ once L := by
    intro x i
    exact mem_once.mpr (by rw [(mem_filter.mp i).2,card_singleton])
  have dis : Disjoint (twice L) (group L a ∪ group L b) :=
    ((Frozen.parts L).2.mono_left subset_union_right).mono_right (union_subset (inc a) (inc b))
  have diff : Disjoint (group L a) (group L b) := groups_disjoint ne
  have n : U.card = 18 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    unfold T
    rw [card_union_of_disjoint dis,card_union_of_disjoint diff,size,
      h.private_full p a,h.private_full p b]
  have eight (x) (i : x ∈ U) : deg A x = 8 := by
    have no : x ∉ twice L := fun j => (mem_sdiff.mp i).2 (mem_union_left _ j)
    have := small x
    have := paid x
    simp only [twice,mem_filter,mem_univ,true_and] at no
    omega
  have bank : (∑ x, load A x) = 56 := by
    have d (x) (i : x ∈ twice L) : (neighborsIn A univ x).card = 7 := by
      have eq := paid x
      rw [(mem_filter.mp i).2] at eq
      change deg A x = 7
      omega
    rw [load_twice small paid,links_flip,links,sum_congr rfl d,sum_const,smul_eq_mul,size]
  have budget : (∑ x ∈ U, load A x) ≤ 32 := by
    have left := charged h m t p s paid long floor ga
    have right := charged h m t p s paid long floor gb
    have eq := sum_sdiff (f := load A) (subset_univ T)
    change (∑ x ∈ U, load A x) + (∑ x ∈ T, load A x) = _ at eq
    have inner : (∑ x ∈ twice L, load A x) = total A L := by
      rw [load_twice small paid,links_self,double_mass A small]
    rw [sum_union dis,sum_union diff,inner,bank] at eq
    omega
  refine ⟨a,b,ne,ga,gb,n,eight,budget,?_⟩
  have line (x) (i : x ∈ U) :
      2 ≤ load A x + 2*(if mass A (dual A univ x) = 136 then 1 else 0) +
        (if mass A (dual A univ x) = 138 then 1 else 0) := by
    have := Parity104.split h.thin x
    have := eight x i
    split_ifs <;> omega
  have all := sum_le_sum line
  rw [sum_const,smul_eq_mul,n,sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,
    ← card_filter] at all
  change 18*2 ≤ (∑ x ∈ U, load A x) +
    2*(U.filter fun x => mass A (dual A univ x) = 136).card +
    (U.filter fun x => mass A (dual A univ x) = 138).card at all
  change 4 ≤ 2*(U.filter fun x => mass A (dual A univ x) = 136).card +
    (U.filter fun x => mass A (dual A univ x) = 138).card
  omega

end Erdos151.Hot105
