import MathProofs.Erdos151.RamseyClasses

/-! The fifteen gains at forty incidences. The individual restoration
floors of §872 are inputs. Counting the distinct partners of a row
avoids enumerating the inventories of its double and triple labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Gain106
open Frozen

abbrev Mark := Fin 6
abbrev Mask := Finset Mark
abbrev Vertex := Fin 34

def cuts := (univ : Mask).powersetCard 2

def order (L : Vertex → Mask) (K : Mask) :=
  (Frozen.inside L (univ \ K)).card + 4

def arcs (A : SimpleGraph Vertex) (L : Vertex → Mask) (K : Mask) :=
  mass A (Frozen.inside L (univ \ K)) +
    2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card)

def overlap (L : Vertex → Mask) (K : Mask) :=
  (univ.filter fun x => K ⊆ L x).card

def floorAt (t d n : ℕ) :=
  if n = 22 then 42 else if n = 23 then 49 else
  if n = 24 then (if t = 2 then 58 else 56) else
  if n = 25 then (if t = 2 ∨ d = 6 then 67 else 66) else
  if n = 26 then (if d = 6 then 76 else if d = 7 then 74 else 73) else
  if n = 27 then 84 else if n = 28 then 93 else 0

def Floors (A : SimpleGraph Vertex) (L : Vertex → Mask) : Prop :=
  ∀ a b : Mark, a ≠ b → order L {a,b} ≤ 28 ∧
    2 * floorAt (blank L).card (min (row L a).card (row L b).card) (order L {a,b}) ≤
      arcs A L {a,b}

variable {A : SimpleGraph Vertex} {L : Vertex → Mask}

theorem overlap_sum (small : ∀ x, (L x).card ≤ 3) (s : (∑ x, (L x).card) = 40) :
    (∑ K ∈ cuts, overlap L K) + 22 = 3*(blank L).card + (once L).card := by
  have count (x : Vertex) :
      (cuts.filter fun K => K ⊆ L x) = (L x).powersetCard 2 := by
    ext K
    simp only [cuts,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  have table : ∀ i ≤ (3 : ℕ), i.choose 2 + 3 =
      2*i + 3*(if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by decide
  have t := sum_congr (s₁ := univ) rfl fun x _ => table _ (small x)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,s] at t
  have one : once L = univ.filter fun x => (L x).card = 1 := by
    ext x
    simp [mem_once]
  unfold overlap
  simp only [card_filter]
  rw [sum_comm,one]
  simp_rw [← card_filter,count,card_powersetCard]
  unfold blank
  omega

theorem union_size (L : Vertex → Mask) (a b : Mark) :
    order L {a,b} + (row L a).card + (row L b).card = 38 + overlap L {a,b} := by
  have outside : Frozen.inside L (univ \ {a,b}) = univ \ (row L a ∪ row L b) := by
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
  have both : (univ.filter fun x => ({a,b} : Mask) ⊆ L x) = row L a ∩ row L b := by
    ext x
    simp [row,insert_subset_iff]
  have size := card_le_card (subset_univ (row L a ∪ row L b))
  rw [card_univ,Fintype.card_fin] at size
  have := card_union_add_card_inter (row L a) (row L b)
  rw [order,outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,overlap,both]
  omega

theorem partners (h : Rows A L) (a : Mark) :
    (row L a).card - 4 ≤ ((univ.erase a).filter fun b => 0 < overlap L {a,b}).card := by
  have sub : (row L a).biUnion L ⊆
      insert a ((univ.erase a).filter fun b => 0 < overlap L {a,b}) := by
    intro b i
    obtain ⟨x,r,m⟩ := mem_biUnion.mp i
    by_cases same : b = a
    · exact mem_insert.mpr (.inl same)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨same,mem_univ _⟩,?_⟩))
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,
      insert_subset (mem_filter.mp r).2 (singleton_subset_iff.mpr m)⟩⟩
  have cap := h.marks _ (h.row_ind a)
  have size := card_le_card sub
  rw [card_insert_of_notMem (by simp)] at size
  omega

private def tally (f : Mark → Mark → ℕ) := ∑ a, ∑ b ∈ univ.erase a, f a b

private theorem swap (f : Mark → Mark → ℕ) : tally (fun a b => f b a) = tally f := by
  have erase (a : Mark) : univ.erase a = univ.filter fun b => b ≠ a := by
    ext b
    simp
  simp only [tally,erase,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [ne_comm]

private theorem orient (f : Mask → ℕ) :
    tally (fun a b => f {a,b}) = 2 * ∑ K ∈ cuts, f K := by
  have line (a : Mark) (_ : a ∈ univ) : (∑ b ∈ univ.erase a, f {a,b}) =
      ∑ K ∈ cuts.filter (fun K => a ∈ K), f K := by
    refine sum_bij (fun b _ => ({a,b} : Mask)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b i
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,card_pair_eq_two_iff.mpr (mem_erase.mp i).1.symm⟩,mem_insert_self _ _⟩
    · intro b i c _ eq
      have m : b ∈ ({a,c} : Mask) := eq ▸ (show b ∈ ({a,b} : Mask) by simp)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left (mem_erase.mp i).1)
    intro K m
    obtain ⟨i,hit⟩ := mem_filter.mp m
    obtain ⟨b,e⟩ := card_eq_one.mp (show (K.erase a).card = 1 by
      rw [card_erase_of_mem hit,(mem_powersetCard.mp i).2])
    have j : b ∈ K.erase a := by rw [e]; simp
    exact ⟨b,mem_erase.mpr ⟨(mem_erase.mp j).1,mem_univ _⟩,by rw [← e,insert_erase hit]⟩
  rw [tally,sum_congr rfl line]
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro K i
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,(mem_powersetCard.mp i).2]

private def eights (d : Mark → ℕ) := (univ.filter fun a => d a = 8).card

private def bySize (v : ℕ) (f : ℕ → ℕ) := (2+v)*f 6 + (4-2*v)*f 7 + v*f 8

private theorem distribution (d : Mark → ℕ) (rangeD : ∀ a, 6 ≤ d a ∧ d a ≤ 8)
    (sumD : (∑ a, d a) = 40) : eights d ≤ 2 ∧
    ∀ f : ℕ → ℕ, (∑ a, f (d a)) = bySize (eights d) f := by
  have splitD (f : ℕ → ℕ) : (∑ a, f (d a)) =
      (univ.filter fun a => d a = 6).card * f 6 +
      (univ.filter fun a => d a = 7).card * f 7 + eights d * f 8 := by
    simp only [eights,card_filter,sum_mul,ite_mul,one_mul,zero_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have := rangeD a
    rcases (show d a = 6 ∨ d a = 7 ∨ d a = 8 by omega) with eq|eq|eq <;> simp [eq]
  have count := splitD (fun _ => 1)
  have size := splitD (fun n => n)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at count
  rw [sumD] at size
  refine ⟨by omega,fun f => ?_⟩
  have six : (univ.filter fun a => d a = 6).card = 2 + eights d := by omega
  have seven : (univ.filter fun a => d a = 7).card = 4 - 2 * eights d := by omega
  rw [splitD,six,seven,bySize]

/- The rate is twice the constant term plus eight, so we can work
in natural numbers. Each distinct partner pays both endpoint weights. -/
private def rate (t v i j : ℕ) :=
  if t = 2 then
    if v = 0 then (if max i j = 6 then 10 else 12)
    else if min i j = 6 then 12 else 10
  else if max i j ≤ 7 then (if min i j = 6 then 12 else 8)
  else if min i j = 6 then 8 else if min i j = 7 then 2 else 0

private def weight (t v i : ℕ) :=
  if t = 2 then (if v = 0 then 2 else if i = 6 then 1 else 3)
  else if i = 6 then 0 else if i = 7 then 2 else 6

private def factor (t : ℕ) := if t = 2 then 4 else 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ t ≤ 3, 2 ≤ t → ∀ v ≤ 2, ∀ i ≤ 8, 6 ≤ i →
    ∀ j ≤ 8, 6 ≤ j → ∀ z ≤ 6,
    let n := 38 + z - (i+j)
    n ≤ 28 → 18*n + rate t v i j + (if 0 < z then weight t v i else 0) +
      (if 0 < z then weight t v j else 0) ≤ 2*floorAt t (min i j) n + 328 + factor t*z := by
  decide +kernel

private def rowPrice (t v i : ℕ) :=
  bySize v (rate t v i) - rate t v i i + 2 * (weight t v i * (i-4))

private theorem minimum : ∀ t ≤ 3, 2 ≤ t → ∀ v ≤ 2,
    (if t = 2 then 420 else 360) ≤ bySize v (rowPrice t v) := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem total (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (small : ∀ x, (L x).card ≤ 3) (s : (∑ x, (L x).card) = 40)
    (profile : ((blank L).card = 2 ∧ (once L).card = 24) ∨
      ((blank L).card = 3 ∧ 22 ≤ (once L).card ∧ (once L).card ≤ 24))
    (low : Floors A L) :
    18 * (∑ K ∈ cuts, order L K) + 2*(if (blank L).card = 2 then 29 else 43 - (once L).card) ≤
      (∑ K ∈ cuts, arcs A L K) + 15*320 := by
  let d := fun a => (row L a).card
  let v := eights d
  let t := (blank L).card
  have lo : 2 ≤ t := by unfold t; omega
  have hi : t ≤ 3 := by unfold t; omega
  have sizes (a) : 6 ≤ d a ∧ d a ≤ 8 :=
    ⟨long a,h.thin.cap _ (subset_univ _) (h.row_ind a)⟩
  obtain ⟨few,dist⟩ := distribution d sizes ((sum_rows L).trans s)
  let r := fun a b => rate t v (d a) (d b)
  let w := fun a b => if 0 < overlap L {a,b} then weight t v (d a) else 0
  have price (a : Mark) (_ : a ∈ univ) : rowPrice t v (d a) ≤
      (∑ b ∈ univ.erase a, r a b) + 2 * ∑ b ∈ univ.erase a, w a b := by
    have base := dist (rate t v (d a))
    rw [← add_sum_erase _ _ (mem_univ a)] at base
    have need := Nat.mul_le_mul_left (weight t v (d a)) (partners h a)
    have paid : (∑ b ∈ univ.erase a, w a b) =
        weight t v (d a) * ((univ.erase a).filter fun b => 0 < overlap L {a,b}).card := by
      unfold w
      rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
    rw [paid]
    unfold rowPrice r
    change weight t v (d a) * (d a - 4) ≤ _ at need
    unfold v at need base ⊢
    omega
  have budget := sum_le_sum price
  rw [dist (rowPrice t v),sum_add_distrib,← mul_sum] at budget
  have lb : (if t = 2 then 420 else 360) ≤ tally r + 2*tally w :=
    (minimum t hi lo v few).trans budget
  have line (a b : Mark) (ne : a ≠ b) :
      18*order L {a,b} + r a b + w a b + w b a ≤
        arcs A L {a,b} + 328 + factor t * overlap L {a,b} := by
    obtain ⟨top,fl⟩ := low a b ne
    have eq : order L {a,b} + d a + d b = 38 + overlap L {a,b} := union_size L a b
    have := sizes a
    have := sizes b
    have bound := table t hi lo v few (d a) (sizes a).2 (sizes a).1
      (d b) (sizes b).2 (sizes b).1 (overlap L {a,b}) (by omega)
    have n : 38 + overlap L {a,b} - (d a+d b) = order L {a,b} := by omega
    dsimp only at bound
    rw [n] at bound
    unfold r w
    rw [show ({b,a} : Mask) = {a,b} from pair_comm _ _]
    exact (bound top).trans (Nat.add_le_add_right (Nat.add_le_add_right fl _) _)
  have result := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ.erase a) fun b i => line a b (mem_erase.mp i).1.symm
  simp only [sum_add_distrib,← mul_sum] at result
  change 18*tally (fun a b => order L {a,b}) + tally r + tally w + tally (fun a b => w b a) ≤
    tally (fun a b => arcs A L {a,b}) + tally (fun _ _ => 328) +
      factor t*tally (fun a b => overlap L {a,b}) at result
  have constant : tally (fun _ _ => 328) = 9840 := by decide +kernel
  rw [orient (order L),swap w,orient (arcs A L),constant,orient (overlap L)] at result
  have count := overlap_sum small s
  unfold factor t at result
  unfold t at lb
  by_cases two : (blank L).card = 2
  · rw [ite_eq_left two] at result lb ⊢
    omega
  rw [ite_eq_right two] at result lb ⊢
  omega

end Erdos151.Gain106
