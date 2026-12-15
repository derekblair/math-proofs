import MathProofs.Erdos151.RamseyRemaining

/-! Prefer a minimum-degree root. If its residual is too dense, move
across an edge. The exceptional cases then have very few missing edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w : V}

theorem Thin.neighbor_bound (h : Thin G S 9) (m : v ∈ S) (e : G.Adj v w) :
    rowsum G S w + 9 ≤ (neighborsIn G S w).card * 9 + (neighborsIn G S v).card := by
  have u := mem_neighbors.mpr ⟨m,e.symm⟩
  have l := sum_le_sum (s := (neighborsIn G S w).erase v)
    (fun _ t => h.deg (mem_neighbors.mp (mem_erase.mp t).2).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem u] at l
  have s := add_sum_erase (neighborsIn G S w) (fun x => (neighborsIn G S x).card) u
  have := card_pos.mpr ⟨v,u⟩
  unfold rowsum
  omega

theorem Thin.outside_root (h : Thin G S 9) (n : S.card = 41) (m : v ∈ S) :
    mass G S + 8 * (neighborsIn G S v).card ≤ 360 + rowsum G S v := by
  have t := h.outside (insert_subset m
    (show neighborsIn G S v ⊆ S from filter_subset _ _))
  have out : v ∉ neighborsIn G S v := fun u => (mem_neighbors.mp u).2.ne rfl
  rw [sum_insert out,card_insert_of_notMem out,n] at t
  unfold rowsum
  omega

theorem Thin.opposite_bound (h : Thin G S 9) (n : S.card = 41) (m : v ∈ S)
    (bad : 369 < mass G (dual G S v) + 18 * (neighborsIn G S v).card)
    (mw : w ∈ S) (e : G.Adj v w) :
    mass G (dual G S w) + 18 * (neighborsIn G S w).card ≤ 369 := by
  have a := h.mass_split m
  have dis : Disjoint (neighborsIn G S v) (neighborsIn G S w) := by
    apply disjoint_left.mpr
    intro z x y
    exact h.tf m mw (mem_neighbors.mp x).1 e (mem_neighbors.mp x).2 (mem_neighbors.mp y).2
  have sub : neighborsIn G S v ∪ neighborsIn G S w ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b := h.outside sub
  rw [card_union_of_disjoint dis,sum_union dis,Nat.add_mul,n] at b
  have c := h.mass_split mw
  unfold rowsum at *
  omega

theorem Thin.switch_root (h : Thin G S 9) (n : S.card = 41) (m : v ∈ S)
    (bad : 369 < mass G (dual G S v) + 18 * (neighborsIn G S v).card) :
    ∃ w ∈ S, G.Adj v w ∧ (neighborsIn G S w).card < 9 ∧
      mass G (dual G S w) + 18 * (neighborsIn G S w).card ≤ 369 := by
  have a := h.mass_split m
  have l : ∃ w ∈ neighborsIn G S v, (neighborsIn G S w).card < 9 := by
    by_contra! no
    have b := sum_le_sum no
    rw [sum_const,smul_eq_mul] at b
    have up := h.outside (empty_subset S)
    simp only [n,card_empty,zero_mul,add_zero,sum_empty] at up
    unfold rowsum at a
    omega
  obtain ⟨w,u,lt⟩ := l
  obtain ⟨mw,e⟩ := mem_neighbors.mp u
  exact ⟨w,mw,e,lt,h.opposite_bound n m bad mw e⟩

/-- When we change roots, one row has length exactly lo − 1. The
total degree sum also lies in a short interval, a singleton for lo = 6. -/
def SwitchedTest {q d : ℕ} (C : List ((Fin q → Fin q → Bool) × ExtensionCert q d))
    (lo a b lower upper : ℕ) : Prop :=
  ∀ X, ResidualGraph a b X → ¬ Listed C X → ColorableNeeds d X →
    ∀ L : Fin q → Finset (Fin d),
      (∃ j, (univ.filter fun i => j ∈ L i).card + 1 = lo) →
      (∑ i, (X i).card) + 2 * ((∑ i, (L i).card) + d) ∈ Icc lower upper →
      layerTest 9 lo 30 a b X L = false

theorem Saturated.changed_root {q d lo a b lower upper : ℕ}
    {C : List ((Fin q → Fin q → Bool) × ExtensionCert q d)}
    (h : Saturated G S 9) (m : v ∈ S) (e : G.Adj v w)
    (small : (neighborsIn G S v).card = lo) (u : w ∈ S)
    (sz : (dual G S w).card = q) (degree : (neighborsIn G S w).card = d)
    (low : ∀ x ∈ S, lo ≤ (neighborsIn G S x).card)
    (ram : ∀ T : Finset V, RamseyOn T 30 8)
    (bound : mass G S ∈ Icc lower upper)
    (lb : 2 * a ≤ mass G (dual G S w)) (ub : mass G (dual G S w) ≤ 2 * b)
    (checked : C.all (fun r => checkExtension r.1 r.2) = true)
    (t : SwitchedTest C lo a b lower upper) : False := by
  apply h.extension_count u sz degree low ram lb ub
  intro X L eq rows
  obtain ⟨j,s⟩ := rows v (mem_neighbors.mpr ⟨m,e.symm⟩)
  cases ok : layerTest 9 lo 30 a b X L with
  | false => rfl
  | true =>
    by_cases known : Listed C X
    · obtain ⟨r,p,f,g⟩ := known
      exact (no_labels (List.all_eq_true.mp checked r p) (rules_of_layer ok g)).elim
    · exact ok.symm.trans (t X (residual_of_layer ok) known (needs_of_layer ok) L
        ⟨j,s.trans small⟩ (eq.symm ▸ bound))

structure Remaining41 : Prop where
  census : Census34
  seven : UnlistedTest examples33 7 108 121
  eight : UnlistedTest examples32 8 98 112
  fromSixToSeven : SwitchedTest examples33 6 121 121 362 362
  fromSixToEight : SwitchedTest examples32 6 112 112 362 362
  fromSevenToEight : SwitchedTest examples32 7 108 112 356 364

variable [Fintype V]

theorem Remaining41.min_seven (t : Remaining41) (h : Saturated G S 9)
    (n : S.card = 41) (m : v ∈ S) : 7 ≤ (neighborsIn G S v).card := by
  have low : ∀ x ∈ S, 6 ≤ (neighborsIn G S x).card := fun _ => h.min41 n
  have bad (x) (u : x ∈ S) (d : (neighborsIn G S x).card = 6) :
      369 < mass G (dual G S x) + 18 * (neighborsIn G S x).card := by
    by_contra! yes
    have q : (dual G S x).card = 34 := by have := dual_size (G := G) u; omega
    have lb := (edge_bounds 8 (by decide) (h.toThin.away u)).2
    rw [q] at lb
    obtain ⟨_,eq⟩ := mass_even G (dual G S x)
    change 236 ≤ mass G (dual G S x) at lb
    exact h.extension u q d low ramsey_eight_counting (by omega) (by omega) t.census.six
  by_contra! no
  have d : (neighborsIn G S v).card = 6 := by have := low v m; omega
  have b := bad v m d
  obtain ⟨w,mw,e,lt,good⟩ := h.toThin.switch_root n m b
  have dw : 7 ≤ (neighborsIn G S w).card := by
    have := low w mw
    exact Nat.lt_of_le_of_ne this (fun eq => (not_lt.mpr good) (bad w mw eq.symm))
  have mass_eq : mass G S = 362 := by
    have c := h.local_count m
    rw [n,d] at c
    have s := h.toThin.mass_split m
    have o := h.toThin.outside_root n m
    omega
  have co := h.toThin.neighbor_bound m e
  have sp := h.toThin.mass_split mw
  have sz := dual_size (G := G) mw
  obtain ⟨_,eq⟩ := mass_even G (dual G S w)
  have bound : mass G S ∈ Icc 362 362 := mem_Icc.mpr ⟨mass_eq.ge,mass_eq.le⟩
  by_cases seven : (neighborsIn G S w).card = 7
  · exact h.changed_root m e d mw (by omega : (dual G S w).card = 33) seven low ramsey_eight_counting
      bound (by omega) (by omega) check33 t.fromSixToSeven
  have eight : (neighborsIn G S w).card = 8 := by omega
  exact h.changed_root m e d mw (by omega : (dual G S w).card = 32) eight low ramsey_eight_counting
    bound (by omega) (by omega) check32 t.fromSixToEight

theorem Remaining41.min_eight (t : Remaining41) (h : Saturated G S 9)
    (n : S.card = 41) (m : v ∈ S) : 8 ≤ (neighborsIn G S v).card := by
  have low : ∀ x ∈ S, 7 ≤ (neighborsIn G S x).card := fun _ => t.min_seven h n
  have bad (x) (u : x ∈ S) (d : (neighborsIn G S x).card = 7) :
      369 < mass G (dual G S x) + 18 * (neighborsIn G S x).card := by
    by_contra! yes
    have q : (dual G S x).card = 33 := by have := dual_size (G := G) u; omega
    have lb := (edge_bounds 8 (by decide) (h.toThin.away u)).2
    rw [q] at lb
    obtain ⟨_,eq⟩ := mass_even G (dual G S x)
    exact h.extension u q d low ramsey_eight_counting lb (by omega)
      (listed_or_remaining check33 t.seven)
  by_contra! no
  have d : (neighborsIn G S v).card = 7 := by have := low v m; omega
  have b := bad v m d
  have near (x) (u : x ∈ neighborsIn G S v) : 8 ≤ (neighborsIn G S x).card := by
    obtain ⟨mx,e⟩ := mem_neighbors.mp u
    have bound := h.toThin.opposite_bound n m b mx e
    exact Nat.lt_of_le_of_ne (low x mx) (fun eq => (not_lt.mpr bound) (bad x mx eq.symm))
  have bound : mass G S ∈ Icc 356 364 := by
    have o := h.toThin.outside_root n m
    have r := sum_le_sum near
    rw [sum_const,smul_eq_mul,d] at r
    have s := h.toThin.mass_split m
    unfold rowsum at s o
    rw [mem_Icc]
    omega
  have lb := (mem_Icc.mp bound).1
  obtain ⟨w,mw,e,lt,good⟩ := h.toThin.switch_root n m b
  have eight : (neighborsIn G S w).card = 8 := by
    have := near w (mem_neighbors.mpr ⟨mw,e⟩)
    omega
  have co := h.toThin.neighbor_bound m e
  have sp := h.toThin.mass_split mw
  have sz := dual_size (G := G) mw
  obtain ⟨_,eq⟩ := mass_even G (dual G S w)
  exact h.changed_root m e d mw (by omega : (dual G S w).card = 32) eight low ramsey_eight_counting
    bound (by omega) (by omega) check32 t.fromSevenToEight

theorem ramsey_41_reduced (t : Remaining41) (S : Finset V) : RamseyOn S 41 10 := by
  apply ramsey_of_saturated (k := 9)
  intro F U n h
  have irr : ¬ Uniform F U 9 := by
    intro full
    obtain ⟨e,eq⟩ := mass_even F U
    rw [full.count,n] at eq
    omega
  obtain ⟨v,m,small,le⟩ := h.toThin.choose_root irr
  have low : ∀ x ∈ U, 8 ≤ (neighborsIn F U x).card := fun _ => t.min_eight h n
  have d : (neighborsIn F U v).card = 8 := by have := low v m; omega
  have q : (dual F U v).card = 32 := by have := dual_size (G := F) m; omega
  have lb := (edge_bounds 8 (by decide) (h.toThin.away m)).2
  rw [q] at lb
  obtain ⟨_,even⟩ := mass_even F (dual F U v)
  exact h.extension m q d low ramsey_eight_counting lb (by omega)
    (listed_or_remaining check32 t.eight)

end Erdos151
