import Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge
import Mathproofs.Combinatorics.TournamentDiameterFourReversal

/-! Top-level fully crossed radius-two case reduction. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (capacity capacity_iff_prefix slack_bounds pool_degree_partition
  exists_star_of_twice exists_in_degree_of_twice)
open Sumner.SignedWing (WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

def CrossedHostCopy (host : Finset V) {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) : Prop :=
  ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
    ∀ p q, WingArc (CrossArc a b) (crossIn x) (crossOut y) p q →
      A (f p).val (f q).val

theorem list_ofFn_sum {k : ℕ} (d : Fin k → ℕ) :
    (List.ofFn d).sum = ∑ i : Fin k, d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ]
    exact congrArg (fun n => d 0 + n) (ih (fun i => d i.succ))

theorem list_ofFn_positive {k : ℕ} (d : Fin k → ℕ) (positive : ∀ i, 0 < d i) :
    ∀ z ∈ List.ofFn d, 0 < z := by
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact positive i

/-- The literal finite maximum is attained by one of the jobs,
    rather than just known to bound each prefix. -/
theorem queue_maximizer (ys : List ℕ) (pos : ∀ z ∈ ys, 0 < z) (nonempty : ys ≠ []) :
    ∃ pre z tail, ys = pre ++ z :: tail ∧
      capacity ys = pre.sum + pre.length + 2*z := by
  classical
  by_contra noMax
  have all := (capacity_iff_prefix ys pos (capacity ys)).mp le_rfl
  have lt : ∀ pre z tail, ys = pre ++ z :: tail →
      pre.sum+pre.length+2*z ≤ capacity ys-1 := by
    intro pre z tail he
    have hLe := all pre z tail he
    have hNe : capacity ys ≠ pre.sum+pre.length+2*z :=
      fun e => noMax ⟨pre,z,tail,he,e⟩
    omega
  have hContra := (capacity_iff_prefix ys pos (capacity ys-1)).mpr lt
  have hpos : 0 < capacity ys := by
    cases ys with
    | nil => exact (nonempty rfl).elim
    | cons z zs =>
      have hz := pos z (by simp)
      have h := all [] z zs (by rfl)
      simp only [List.sum_nil,List.length_nil,zero_add] at h
      omega
  omega

/-- Exact previously-forbidden peripheral pivot sizes translate to
    the opposite degree floors. The average supplies a high witness,
    so a degree below the average also lies below the peripheral cap. -/
theorem floors_from_no_peripheral (T : Tournament A) (host : Finset V)
    (X Y a b x₀ y₀ : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ X) (hy : y₀ ≤ Y) (size : host.card = hostOrder X Y a b)
    (forbidOut : ∀ s ∈ host, ¬ (half X Y a b ≤ (outPool A host s).card ∧
      2*(half X Y a b-y₀)-2 ≤ (outPool A host s).card))
    (forbidIn : ∀ s ∈ host, ¬ (half X Y a b ≤ (inPool A host s).card ∧
      2*(half X Y a b-x₀)-2 ≤ (inPool A host s).card)) :
    (∀ s ∈ host, 2*y₀+2 ≤ (inPool A host s).card) ∧
    (∀ s ∈ host, 2*x₀+2 ≤ (outPool A host s).card) := by
  let k := half X Y a b
  have ke : k = X+Y+(a+b) := rfl
  have hp : 0 < k := by omega
  have hr : 2*k ≤ host.card := by rw [size] <;> exact le_rfl
  obtain ⟨O⟩ := exists_star_of_twice A T true host k hp hr
  obtain ⟨s,hs,hi⟩ := exists_in_degree_of_twice A T host k hp hr
  have ho : k ≤ (outPool A host O.center).card := by
    have hsub : O.leaves ⊆ outPool A host O.center :=
      fun w hw => Finset.mem_filter.mpr ⟨O.leaves_in hw,O.edges w hw⟩
    have hh := Finset.card_le_card hsub
    rwa [O.leaf_count] at hh
  have highOut : k < 2*(k-y₀)-2 := by
    have hh := forbidOut O.center O.center_in
    change ¬ (k ≤ (outPool A host O.center).card ∧
      2*(k-y₀)-2 ≤ (outPool A host O.center).card) at hh
    omega
  have highIn : k < 2*(k-x₀)-2 := by
    have hh := forbidIn s hs
    change ¬ (k ≤ (inPool A host s).card ∧
      2*(k-x₀)-2 ≤ (inPool A host s).card) at hh
    omega
  constructor
  · intro z hz
    have deg := pool_degree_partition A T host hz
    rw [size] at deg
    have hz' := forbidOut z hz
    change ¬ (k ≤ (outPool A host z).card ∧ 2*(k-y₀)-2 ≤ (outPool A host z).card) at hz'
    apply peripheral_opposite_floor X Y a b y₀ _ _ ha hb hy deg
    change (outPool A host z).card ≤ 2*(k-y₀)-3
    omega
  · intro z hz
    have deg := pool_degree_partition A T host hz
    change (inPool A host z).card + (outPool A host z).card = _ at deg
    rw [size] at deg
    have hz' := forbidIn z hz
    change ¬ (k ≤ (inPool A host z).card ∧ 2*(k-x₀)-2 ≤ (inPool A host z).card) at hz'
    change (inPool A host z).card + (outPool A host z).card = 2*k-1 at deg
    omega

/-- Actual low/high partition data exported to both extreme directions. -/
structure CrossedPartition (A : V → V → Prop) [DecidableRel A]
    (host : Finset V) (X Y a b u v : ℕ) where
  low : Finset V
  high : Finset V
  lowSub : low ⊆ host
  highSub : high ⊆ host
  cover : low ∪ high = host
  disjoint : Disjoint low high
  lowCap : ∀ z ∈ low, (outPool A host z).card < X+v
  highCap : ∀ z ∈ high, (inPool A host z).card < Y+u
  lowLower : 2*X+2*arms a b+1 ≤ low.card+2*u
  highLower : 2*Y+2*arms a b+1 ≤ high.card+2*v
  lowIn : ∀ z ∈ low, X+2*Y+2*arms a b ≤ (inPool A host z).card+v
  highOut : ∀ z ∈ high, 2*X+Y+2*arms a b ≤ (outPool A host z).card+u

theorem make_crossed_partition (T : Tournament A) (host : Finset V)
    (X Y a b u v : ℕ) (ha : 0 < a) (hb : 0 < b) (haY : a ≤ Y) (hbX : b ≤ X)
    (hu : u ≤ Y) (hv : v ≤ X) (size : host.card = hostOrder X Y a b)
    (noCenter : ∀ z ∈ host, ¬ (Y+u ≤ (inPool A host z).card ∧
      X+v ≤ (outPool A host z).card)) :
    Nonempty (CrossedPartition A host X Y a b u v) := by
  let L := host.filter (fun z => (outPool A host z).card < X+v)
  let H := host.filter (fun z => (inPool A host z).card < Y+u)
  have lSub : L ⊆ host := fun _ h => (Finset.mem_filter.mp h).1
  have hSub : H ⊆ host := fun _ h => (Finset.mem_filter.mp h).1
  have lCap : ∀ z ∈ L, (outPool A host z).card < X+v :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hCap : ∀ z ∈ H, (inPool A host z).card < Y+u :=
    fun _ h => (Finset.mem_filter.mp h).2
  have sum (z : V) (hz : z ∈ host) :
      (inPool A host z).card+(outPool A host z).card = hostOrder X Y a b-1 := by
    have hh := pool_degree_partition A T host hz
    rwa [size] at hh
  have disj : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro z hl hh
    exact low_high_disjoint X Y a b u v _ _ ha hb hu hv
      (sum z (lSub hl)) ⟨lCap z hl,hCap z hh⟩
  have un : L ∪ H = host := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hh | hh
      · exact lSub hh
      · exact hSub hh
    · intro hz
      have hn := noCenter z hz
      by_cases h : (outPool A host z).card < X+v
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz,h⟩))
      · have hi : (inPool A host z).card < Y+u := by omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz,hi⟩))
  have cnt : L.card+H.card = hostOrder X Y a b := by
    rw [← Finset.card_union_of_disjoint disj,un,size]
  have lUpper : L.card ≤ 2*(X+v)-1 :=
    card_low_outdegree_subset A T host L (X+v) (by omega) lSub lCap
  have hUpper : H.card ≤ 2*(Y+u)-1 :=
    card_low_indegree_subset A T host H (Y+u) (by omega) hSub hCap
  obtain ⟨lLower,hLower⟩ := partition_lower_bounds X Y a b u v _ _ ha hb haY hbX cnt lUpper hUpper
  refine ⟨⟨L,H,lSub,hSub,un,disj,lCap,hCap,lLower,hLower,?_,?_⟩⟩
  · intro z hz
    exact (partition_degree_floors X Y a b u v _ _ ha hb (sum z (lSub hz))).1 (lCap z hz)
  · intro z hz
    exact (partition_degree_floors X Y a b u v _ _ ha hb (sum z (hSub hz))).2 (hCap z hz)

/-- Exact boundary of the remaining small-floor geometric construction.
    Both the finite maximizing job and its two mass inequalities are
    supplied by the dispatcher below, not by this continuation. -/
def ExtremeSmallCase : Prop :=
  ∀ (T : Tournament A) (host L H : Finset V)
    (a b X Y u v : ℕ) (x : Fin b → ℕ) (y : Fin (a+1) → ℕ),
    0 < a → 0 < b → b ≤ X → a+1 ≤ Y →
    (∑ j : Fin b, x j) = X → (∑ i : Fin (a+1), y i) = Y →
    host.card = hostOrder X Y (a+1) b →
    L ⊆ host → H ⊆ host → L ∪ H = host →
    (∀ z ∈ L, (outPool A host z).card < X+v) →
    v ≤ X → u ≤ Y → u ≤ y 0 + (a+1)-1 →
    2*X+2*(a+1) ≤ Y →
    2*Y+2*arms (a+1) b+1 ≤ H.card+2*v →
    (∀ z ∈ H, 2*X+Y+2*arms (a+1) b ≤ (outPool A host z).card+u) →
    3*X+(a+1) < Y+b+3 →
    (∀ j, 0 < x j) → capacity (List.ofFn x) = X+v →
    CrossedHostCopy A host x y

/-- Run one extreme direction. Choose the literal maximizing job and
    prove that it is not first. Both mass inequalities follow from
    sorted prefixes; the threshold selecting large vs. small is exact. -/
theorem extreme_from_partition (T : Tournament A) (host : Finset V)
    (a b X Y u v : ℕ) (x : Fin b → ℕ) (y : Fin (a+1) → ℕ)
    (hb : 0 < b) (xCount : b ≤ X) (yCount : a+1 ≤ Y)
    (xSum : (∑ j : Fin b, x j) = X) (ySum : (∑ i : Fin (a+1), y i) = Y)
    (xp : ∀ j, 0 < x j) (yp : ∀ i, 0 < y i)
    (sorted : (List.ofFn y).Pairwise (fun r s : ℕ => s ≤ r))
    (size : host.card = hostOrder X Y (a+1) b)
    (capX : capacity (List.ofFn x) = X+v)
    (capY : capacity (List.ofFn y) = Y+u)
    (hu : u ≤ Y) (hv : v ≤ X) (largest : u ≤ y 0+(a+1)-1)
    (extreme : X+(a+1)+1 ≤ u)
    (nonfit : 2*y 0+2 < capacity (List.ofFn y))
    (floor : ∀ z ∈ host, 2*y 0+2 ≤ (inPool A host z).card)
    (P : CrossedPartition A host X Y (a+1) b u v)
    (small : ExtremeSmallCase A) :
    CrossedHostCopy A host x y := by
  let ys := List.ofFn y
  have repr : ys = y 0 :: List.ofFn (fun i : Fin a => y i.succ) := List.ofFn_succ
  have head : ys = y 0 :: ys.tail := by
    have ht : ys.tail = List.ofFn (fun i : Fin a => y i.succ) := congrArg List.tail repr
    rw [ht] <;> exact repr
  have nonempty : ys ≠ [] := by
    intro he
    have hlen : ys.length = a+1 := List.length_ofFn
    simp [he] at hlen
  obtain ⟨pre,z,tail,he,maxEq⟩ :=
    queue_maximizer ys (list_ofFn_positive y yp) nonempty
  have head' : pre ++ z :: tail = y 0 :: (pre ++ z :: tail).tail := by
    have hh := head
    rw [he] at hh
    exact hh
  let j := pre.length + 1
  have jLo : 2 ≤ j :=
    nonfirst_maximizing_prefix pre tail z (y 0) (capacity ys) head' maxEq nonfit
  have jHi : j ≤ a+1 := by
    have hlen : ys.length = a+1 := List.length_ofFn
    rw [he,List.length_append,List.length_cons] at hlen
    dsimp [j]
    omega
  have ha : 0 < a := by omega
  have allSum : Y = (pre ++ z :: tail).sum := by
    rw [← he]
    exact ((list_ofFn_sum y).trans ySum).symm
  have hpos : Y ≤ capacity ys := by
    change capacity ys = Y+u at capY
    omega
  have slack : u = capacity ys-Y := by
    change capacity ys = Y+u at capY
    omega
  have hpivot : u + tail.sum + 1 = z+j :=
    maximizing_prefix_slack pre tail z (capacity ys) Y u maxEq allSum hpos slack
  have preOrder : ∀ q ∈ pre, z ≤ q := by
    have hs : ys.Pairwise (fun r s : ℕ => s ≤ r) := sorted
    rw [he] at hs
    intro q hq
    exact (List.pairwise_append.mp hs).2.2 q hq z (by simp)
  have product : j*z ≤ Y := by
    rw [allSum]
    exact sorted_prefix_product pre tail z preOrder
  have mass := extreme_leaf_mass X Y (a+1) u j z tail.sum extreme jLo jHi hpivot product
  by_cases hLarge : X+arms (a+1) b ≤ 2*y 0+2
  · exact extreme_large_host_embedding A T host P.low P.high a b X Y u v x y
      ha hb xCount yCount xSum ySum size P.lowSub P.highSub P.cover P.lowCap
      hv hu largest mass.2 P.highLower P.highOut floor hLarge
  · have hm : z ∈ ys := by rw [he]; simp
    have hzMax : z ≤ y 0 := by
      have hs : ys.Pairwise (fun r s : ℕ => s ≤ r) := sorted
      rw [head] at hs hm
      rcases List.mem_cons.mp hm with h | h
      · exact h.le
      · exact (List.pairwise_cons.mp hs).1 z h
    have strong := (extreme_small_floor_mass X Y (a+1) b (y 0) j z
      xCount jHi hzMax mass.1 product (by omega)).2
    exact small T host P.low P.high a b X Y u v x y
      ha hb xCount yCount xSum ySum size P.lowSub P.highSub P.cover P.lowCap
      hv hu largest mass.2 P.highLower P.highOut strong xp capX

/-- Bounds for the slacks on one explicitly indexed positive descending
    queue. The sum is the true total of all named bundles. -/
theorem ofFn_queue_bounds (a : ℕ) (y : Fin (a+1) → ℕ) (Y : ℕ)
    (total : (∑ i : Fin (a+1), y i) = Y)
    (positive : ∀ i, 0 < y i)
    (sorted : (List.ofFn y).Pairwise (fun r s : ℕ => s ≤ r)) :
    let u := capacity (List.ofFn y)-Y
    capacity (List.ofFn y) = Y+u ∧
      a+1 ≤ u ∧ u ≤ Y ∧ u ≤ y 0+(a+1)-1 := by
  dsimp
  have sum := (list_ofFn_sum y).trans total
  have pos := list_ofFn_positive y positive
  have cap := Sumner.StarForest.total_plus_count_le_capacity (List.ofFn y) pos
  rw [sum,List.length_ofFn] at cap
  have e : List.ofFn y = y 0 :: List.ofFn (fun i : Fin a => y i.succ) :=
    List.ofFn_succ
  have sb := slack_bounds (y 0) (List.ofFn (fun i : Fin a => y i.succ))
    (by simpa only [← e] using pos) (by simpa only [← e] using sorted)
  change
    (y 0 :: List.ofFn (fun i : Fin a => y i.succ)).length ≤
        capacity (y 0 :: List.ofFn (fun i : Fin a => y i.succ)) -
          (y 0 :: List.ofFn (fun i : Fin a => y i.succ)).sum ∧ _ at sb
  rw [←e,List.length_ofFn,sum] at sb
  omega

/-- The remaining high-score extension obligation. Its two orientations
    are kept explicit so a future induction can separately supply the
    smaller-tree embedding used by each peripheral pivot. -/
def PeripheralCase (host : Finset V) {a b : ℕ} (x : Fin (b+1) → ℕ)
    (y : Fin (a+1) → ℕ) (X Y : ℕ) : Prop :=
    (∀ s ∈ host,
      half X Y (a+1) (b+1) ≤ (outPool A host s).card →
      2*(half X Y (a+1) (b+1)-y 0)-2 ≤ (outPool A host s).card →
      CrossedHostCopy A host x y) ∧
    (∀ s ∈ host,
      half X Y (a+1) (b+1) ≤ (inPool A host s).card →
      2*(half X Y (a+1) (b+1)-x 0)-2 ≤ (inPool A host s).card →
      CrossedHostCopy A host x y)

/-- Actual top-level fully crossed driver, conditional only on the
    peripheral extension and small-floor geometric continuations.
    The queue-compatible, moderate, both one-floor, and both extreme
    large-floor branches are dispatched to concrete embeddings. -/
theorem fully_crossed_driver (T : Tournament A) (host : Finset V)
    (a b X Y : ℕ) (x : Fin (b+1) → ℕ) (y : Fin (a+1) → ℕ)
    (xSum : (∑ i : Fin (b+1), x i) = X) (ySum : (∑ i : Fin (a+1), y i) = Y)
    (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (xSorted : (List.ofFn x).Pairwise (fun r s : ℕ => s ≤ r))
    (ySorted : (List.ofFn y).Pairwise (fun r s : ℕ => s ≤ r))
    (size : host.card = hostOrder X Y (a+1) (b+1))
    (peripheral : PeripheralCase A host x y X Y)
    (small : ExtremeSmallCase A) (smallOpp : ExtremeSmallCase (oppositeArc A)) :
    CrossedHostCopy A host x y := by
  classical
  by_contra avoid
  let u := capacity (List.ofFn y)-Y
  let v := capacity (List.ofFn x)-X
  have yu : capacity (List.ofFn y) = Y+u ∧ a+1 ≤ u ∧ u ≤ Y ∧ u ≤ y 0+(a+1)-1 :=
    ofFn_queue_bounds a y Y ySum yp ySorted
  have xv : capacity (List.ofFn x) = X+v ∧ b+1 ≤ v ∧ v ≤ X ∧ v ≤ x 0+(b+1)-1 :=
    ofFn_queue_bounds b x X xSum xp xSorted
  obtain ⟨capY,aU,uY,uLargest⟩ := yu
  obtain ⟨capX,bV,vX,vLargest⟩ := xv
  have aY : a+1 ≤ Y := aU.trans uY
  have bX : b+1 ≤ X := bV.trans vX
  have xFirst : x 0 ≤ X := by
    have h := xSum
    rw [Fin.sum_univ_succ] at h
    omega
  have yFirst : y 0 ≤ Y := by
    have h := ySum
    rw [Fin.sum_univ_succ] at h
    omega
  have noCenter : ∀ z ∈ host, ¬ (Y+u ≤ (inPool A host z).card ∧
      X+v ≤ (outPool A host z).card) := by
    have h := no_queue_center_of_avoidance A T host x y xp yp avoid
    simpa only [capY,capX] using h
  have notOut : ∀ s ∈ host, ¬ (half X Y (a+1) (b+1) ≤ (outPool A host s).card ∧
      2*(half X Y (a+1) (b+1)-y 0)-2 ≤ (outPool A host s).card) :=
    fun s hs hh => avoid (peripheral.1 s hs hh.1 hh.2)
  have notIn : ∀ s ∈ host, ¬ (half X Y (a+1) (b+1) ≤ (inPool A host s).card ∧
      2*(half X Y (a+1) (b+1)-x 0)-2 ≤ (inPool A host s).card) :=
    fun s hs hh => avoid (peripheral.2 s hs hh.1 hh.2)
  obtain ⟨floorIn,floorOut⟩ := floors_from_no_peripheral A T host X Y (a+1) (b+1)
    (x 0) (y 0) (by omega) (by omega) xFirst yFirst size notOut notIn
  let B := oppositeArc A
  letI : DecidableRel B := oppositeArc_decidable A
  have TB : Tournament B := oppositeTournament T
  have revSize : host.card = hostOrder Y X (b+1) (a+1) := by
    rw [size]
    simp only [hostOrder,half,arms]
    omega
  have revNoCenter : ∀ z ∈ host, ¬ (X+v ≤ (inPool B host z).card ∧
      Y+u ≤ (outPool B host z).card) := by
    intro z hz h
    exact noCenter z hz ⟨h.2,h.1⟩
  by_cases fitY : capacity (List.ofFn y) ≤ 2*y 0+2
  · have yf : ∀ z ∈ host, capacity (List.ofFn y) ≤ (inPool A host z).card :=
      fun z hz => fitY.trans (floorIn z hz)
    have excl : ∀ z ∈ host, (outPool A host z).card < X+v := by
      intro z hz
      have h := noCenter z hz
      have h' := yf z hz
      rw [capY] at h'
      omega
    exact avoid (one_queue_host_embedding A T host (a+1) b X Y v x y
      xp yp xSum ySum bX aY size vX vLargest yf excl)
  by_cases fitX : capacity (List.ofFn x) ≤ 2*x 0+2
  · have xf : ∀ z ∈ host, capacity (List.ofFn x) ≤ (inPool B host z).card :=
      fun z hz => fitX.trans (floorOut z hz)
    have excl : ∀ z ∈ host, (outPool B host z).card < Y+u := by
      intro z hz
      have h := revNoCenter z hz
      have h' := xf z hz
      rw [capX] at h'
      omega
    have rev : CrossedHostCopy B host y x :=
      one_queue_host_embedding B TB host (b+1) a Y X u y x
        yp xp ySum xSum aY bX revSize uY uLargest xf excl
    exact avoid (embedding_of_opposite A host x y rev)
  by_cases moderateU : u ≤ X+(a+1)
  · by_cases moderateV : v ≤ Y+(b+1)
    · exact avoid (moderate_host_embedding A T host X Y (a+1) (b+1) u v x y
        (by omega) (by omega) aY bX xSum ySum size uY vX moderateU moderateV noCenter)
    · obtain ⟨P⟩ := make_crossed_partition B TB host Y X (b+1) (a+1) v u
        (by omega) (by omega) bX aY vX uY revSize revNoCenter
      have rev : CrossedHostCopy B host y x := extreme_from_partition B TB host
        b (a+1) Y X v u y x (by omega) aY bX ySum xSum yp xp xSorted revSize
        capY capX vX uY vLargest (by omega) (by omega) floorOut P smallOpp
      exact avoid (embedding_of_opposite A host x y rev)
  · obtain ⟨P⟩ := make_crossed_partition A T host X Y (a+1) (b+1) u v
      (by omega) (by omega) aY bX uY vX size noCenter
    exact avoid (extreme_from_partition A T host a (b+1) X Y u v x y
      (by omega) bX aY xSum ySum xp yp ySorted size capX capY uY vX uLargest
      (by omega) (by omega) floorIn P small)

#print axioms Sumner.DiameterFour.queue_maximizer
#print axioms Sumner.DiameterFour.floors_from_no_peripheral
#print axioms Sumner.DiameterFour.make_crossed_partition
#print axioms Sumner.DiameterFour.extreme_from_partition
#print axioms Sumner.DiameterFour.ofFn_queue_bounds
#print axioms Sumner.DiameterFour.fully_crossed_driver

end Sumner.DiameterFour
