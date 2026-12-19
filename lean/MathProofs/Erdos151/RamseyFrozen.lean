import MathProofs.Erdos151.RamseyDensity
import MathProofs.Erdos151.ProtectedCut

/-! For the transversal it suffices to exclude a low degree, even in an
unsaturated graph. Freeze six spokes and saturate only away from the
root. This leaves just one order of residual graph to consider. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

/-- Interpolate between the original neighborhood and a saturated one.
Then cover every missing edge that does not touch the root. -/
theorem Thin.freeze_six (h : Thin G S 9) (n : S.card = 41) (m : v ∈ S)
    (low : (neighborsIn G S v).card ≤ 6) :
    ∃ F, Thin F S 9 ∧ (neighborsIn F S v).card = 6 ∧ CoversAway F S v := by
  obtain ⟨H,sub,sat⟩ := h.saturate_ext
  have incl : neighborsIn G S v ⊆ neighborsIn H S v := fun _ t =>
    mem_neighbors.mpr ⟨(mem_neighbors.mp t).1,sub (mem_neighbors.mp t).2⟩
  obtain ⟨J,a,b,size⟩ := exists_subsuperset_card_eq incl low (sat.min41 n m)
  let K := spokes H G v J
  have lower : G ≤ K := fun _ _ e => .inl e
  have upper : K ≤ H := spokes_le sub
  have nk : neighborsIn K S v = J := by
    ext x
    constructor
    · intro u
      obtain ⟨t,e⟩ := mem_neighbors.mp u
      rcases e with g|⟨f,s⟩
      · exact a (mem_neighbors.mpr ⟨t,g⟩)
      · exact s.elim And.right (fun z => (f.ne z.1.symm).elim)
    · intro t
      obtain ⟨u,e⟩ := mem_neighbors.mp (b t)
      exact mem_neighbors.mpr ⟨u,.inr ⟨e,.inl ⟨rfl,t⟩⟩⟩
  have thin : Thin K S 9 := ⟨fun _ _ _ i j t e f g =>
    sat.tf i j t (upper e) (upper f) (upper g),fun I s ind => h.cap I s (ind.subgraph lower)⟩
  obtain ⟨F,_,r,fixed,c⟩ := thin.saturate_away {v}
  refine ⟨F,r,by rw [fixed v (mem_singleton_self _),nk,size],?_⟩
  exact fun _ _ i j x y => c i j (fun u => x (mem_singleton.mp u))
    (fun u => y (mem_singleton.mp u))

/-- If all six rows have four private vertices, every distant vertex
must meet all six private parts. This leaves at most two neighbors
inside the distant set. -/
theorem Thin.full_private (h : Thin G S 9) (m : v ∈ S)
    (d : (neighborsIn G S v).card = 6) (full : (singles G S v).card = 24) :
    (distant G S v).card ≠ 8 := by
  let N := neighborsIn G S v
  let D := distant G S v
  let P := singles G S v
  have one (i) (u : i ∈ P) : (neighborsIn G N i).card = 1 := (mem_filter.mp u).2
  have upper (w) (u : w ∈ N) : (neighborsIn G P w).card ≤ 4 := by
    have t := h.private_capacity m u
    unfold P
    omega
  have exact_row (w) (u : w ∈ N) : (neighborsIn G P w).card = 4 := by
    by_contra ne
    have t := sum_lt_sum upper ⟨w,u,lt_of_le_of_ne (upper w u) ne⟩
    rw [incidence_flip,sum_congr rfl one,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at t
    change P.card * 1 < N.card * 4 at t
    change P.card = 24 at full
    change N.card = 6 at d
    omega
  have bound (x) (u : x ∈ D) : (neighborsIn G D x).card ≤ 2 := by
    let I := neighborsIn G P x
    have pos (w) (t : w ∈ N) : 1 ≤ (neighborsIn G I w).card := by
      apply Nat.succ_le_of_lt
      apply card_pos.mpr
      by_contra no
      have sub : P ⊆ dual G S v := filter_subset _ _
      have b : neighborsIn G P w ⊆ P := filter_subset _ _
      have ind : Independent G (neighborsIn G P w) :=
        (neighbors_independent h.tf (mem_neighbors.mp t).1).subset
          (filter_subset_filter _ (sub.trans sdiff_subset))
      have inc : insert x (neighborsIn G P w) ⊆ dual G S v :=
        insert_subset (mem_filter.mp u).1 (b.trans sub)
      have avoid : ∀ y ∈ neighborsIn G P w, ¬ G.Adj x y :=
        fun y a e => no ⟨y,mem_neighbors.mpr
          ⟨mem_neighbors.mpr ⟨b a,e⟩,(mem_neighbors.mp a).2⟩⟩
      have s := h.substitute (T := {w}) m inc (ind.insert_of avoid) (by
        intro y a
        rcases mem_insert.mp a with rfl|i
        · rw [card_eq_zero.mp (mem_filter.mp u).2]
          exact empty_subset _
        have r : w ∈ label G S v y := mem_neighbors.mpr ⟨t,(mem_neighbors.mp i).2.symm⟩
        have k : (label G S v y).card = 1 := one _ (b i)
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr r)
          (by rw [k,card_singleton])).symm.subset)
      have out : x ∉ neighborsIn G P w := fun i =>
        Nat.zero_ne_one (((mem_filter.mp u).2).symm.trans (one _ (b i)))
      rw [card_insert_of_notMem out,exact_row w t,card_singleton,d] at s
      omega
    have reach := sum_le_sum pos
    rw [sum_const,smul_eq_mul,incidence_flip,
      sum_congr rfl (fun i t => one i (mem_neighbors.mp t).1),sum_const,smul_eq_mul] at reach
    have dis : Disjoint (neighborsIn G D x) I := by
      apply disjoint_left.mpr
      intro y i j
      exact Nat.zero_ne_one ((mem_filter.mp (mem_neighbors.mp i).1).2.symm.trans
        (one y (mem_neighbors.mp j).1))
    have sub : neighborsIn G D x ∪ I ⊆ neighborsIn G (dual G S v) x :=
      union_subset (filter_subset_filter _ (filter_subset _ _))
        (filter_subset_filter _ (filter_subset _ _))
    have t := (card_le_card sub).trans ((h.away m).deg (mem_filter.mp u).1)
    rw [card_union_of_disjoint dis] at t
    unfold I at t
    change N.card = 6 at d
    omega
  intro size
  have high := (edge_bounds 3 (by decide) (h.distant_cap m d (by decide : 9 = 3 + 6))).2
  rw [size] at high
  change 20 ≤ mass G D at high
  have low := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at low
  change D.card = 8 at size
  unfold mass at high
  omega

theorem Thin.frozen_upper (h : Thin G S 9) (n : S.card = 41) (m : v ∈ S)
    (d : (neighborsIn G S v).card = 6) : mass G (dual G S v) ≤ 268 := by
  have t := (h.distant_cap m d (by decide : 9 = 3 + 6)).excludes (ramsey_four _)
  have a := h.unsaturated_count m
  have b := h.private_total m
  have q := dual_size (G := G) m
  have eq := h.mass_split m
  have sub : insert v (neighborsIn G S v) ⊆ S := insert_subset m (filter_subset _ _)
  have dis : Disjoint (insert v (neighborsIn G S v)) (distant G S v) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_filter.mp j).1).2 i
  have p := h.outside_distant m sub dis
  have out : v ∉ neighborsIn G S v := fun u => (mem_neighbors.mp u).2.ne rfl
  rw [sum_insert out,card_insert_of_notMem out,d,n] at p
  rw [d] at a b
  unfold rowsum at a eq
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  by_contra! many
  exact h.full_private m d (by omega) (by omega)

omit [Fintype V] in
/-- Away from the root, the only possible distant vertex is the root.
Even that one exception cannot support degree at most five. -/
theorem Thin.frozen_min (h : Thin G S 9) (n : S.card = 41)
    (c : CoversAway G S v) (d : (neighborsIn G S v).card = 6) (x : V) (m : x ∈ S) :
    6 ≤ (neighborsIn G S x).card := by
  by_cases eq : x = v
  · rw [eq,d]
  have sub : distant G S x ⊆ {v} := by
    intro y u
    obtain ⟨i,p⟩ := mem_filter.mp u
    obtain ⟨my,yx,no⟩ := mem_dual.mp i
    by_contra out
    obtain ⟨z,mz,xz,yz⟩ := c m my eq (fun e => out (mem_singleton.mpr e)) yx.symm no
    have := card_pos.mpr (show (label G S x y).Nonempty from
      ⟨z,mem_label.mpr ⟨mz,xz,yz⟩⟩)
    omega
  have small := card_le_card sub
  rw [card_singleton] at small
  have a := h.unsaturated_count m
  have b := h.private_total m
  have r := h.rowsum_le x
  have q := dual_size (G := G) m
  by_contra! low
  generalize (neighborsIn G S x).card = deg at *
  interval_cases deg <;> omega

/-- With at most one edge added to the 129-edge base, the original
certificates use no demand of the form (x,x). They apply even when the
root has nonneighbors at distance greater than two. -/
theorem reject_frozen {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (inside : Contains34 X) (small : (∑ i, (X i).card) ≤ 260) :
    layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have r := residual_of_layer ok
    have old : ResidualGraph 117 130 X :=
      ⟨r.loopless,r.edge,by have := r.lower; omega,small,r.cap⟩
    obtain ⟨v,m,p,copy⟩ := covers34 old inside
    obtain ⟨⟨w,C⟩,u,rfl⟩ := List.mem_map.mp m
    exact (no_labels (List.all_eq_true.mp check34_frozen _ u) (rules_of_layer ok copy)).elim

/-- Only the 34-vertex layer. The last Boolean argument disables the
nonempty-label and saturated root conditions, retaining all other tests. -/
def Frozen34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 134 X →
    ((∑ i, (X i).card) ≤ 260 → ¬ Contains34 X) →
    ∀ L : Fin 34 → Finset (Fin 6), layerTest 9 6 30 118 134 X L false = false

/-- A minimal census up to 130 leaves just the four higher counts on
this route. No tests on 32 or 33 vertices occur here. -/
theorem Census34.frozen (c : Census34)
    (high : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 131 134 X →
      ∀ L : Fin 34 → Finset (Fin 6), layerTest 9 6 30 118 134 X L false = false) :
    Frozen34 := by
  intro X r out L
  by_cases small : (∑ i, (X i).card) ≤ 260
  · exact (out small (c.contains ⟨r.loopless,r.edge,r.lower,small,r.cap⟩)).elim
  obtain ⟨_,t⟩ := mass_even r.graph univ
  rw [r.mass_eq] at t
  exact high X ⟨r.loopless,r.edge,by omega,r.upper,r.cap⟩ L

theorem Frozen34.degree (t : Frozen34) : DegreeBound V 41 7 := by
  intro G S v h many m
  obtain ⟨T,i,s,n⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m)
    (by simp : ({v} : Finset V).card ≤ 41) many
  have mt := singleton_subset_iff.mp i
  by_contra! low
  have lt : (neighborsIn G T v).card ≤ 6 :=
    (card_le_card (filter_subset_filter _ s)).trans (Nat.le_of_lt_succ low)
  obtain ⟨F,r,d,c⟩ := (h.restrict s).freeze_six n mt lt
  have size : (dual F T v).card = 34 := by have := dual_size (G := F) mt; omega
  have lb := (edge_bounds 8 (by decide) (r.away mt)).2
  rw [size] at lb
  apply r.extension_count (full := false) (a := 118) (b := 134) c (by simp) mt size d
    (r.frozen_min n c d) ramsey_eight_counting lb (r.frozen_upper n mt d)
  intro X L _ _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    exact ok.symm.trans (t X (residual_of_layer ok)
      (fun small inside => Bool.noConfusion (ok.symm.trans (reject_frozen inside small))) L)

/-- Only a degree bound for unsaturated graphs is needed. -/
theorem bound_from_degree (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (low : DegreeBound V 41 7) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core =>
    finish_protected hk bd core low (.inl rfl) n

/-- A route at orders 63 and 64 with no 32- or 33-vertex tests. -/
theorem bound_from_frozen (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : Frozen34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_degree G hk n h t.degree

end Erdos151
