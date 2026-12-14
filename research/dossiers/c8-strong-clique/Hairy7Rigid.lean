import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

set_option linter.unusedSectionVars false

open Finset

namespace Hairy7Rigid

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj]
variable (c l : Fin 7 ↪ V)

def Core (v : V) : Prop := ∃ i, v = c i

theorem neighbors (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7) (i : Fin 7) :
    ∀ x, G.Adj (c i) x → x = l i ∨ ∃ j, j ≠ i ∧ x = c j := by
  let K := ((univ : Finset (Fin 7)).erase i).map c
  let B := insert (l i) K
  have hn : l i ∉ K := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    exact (sep j i) eq
  have hcard : B.card = 7 := by
    dsimp [B, K]
    rw [card_insert_of_notMem hn, card_map, card_erase_of_mem (mem_univ i)]
    simp
  have hsub : B ⊆ G.neighborFinset (c i) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (G.mem_neighborFinset _ _).mpr (spoke i)
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact (G.mem_neighborFinset _ _).mpr (clique i j (ne_of_mem_erase hj).symm)
  have hEq : B = G.neighborFinset (c i) := by
    exact eq_of_subset_of_card_le hsub (by simpa [hcard] using cap i)
  intro x hx
  have hh : x ∈ B := hEq ▸ (G.mem_neighborFinset _ _).mpr hx
  rcases mem_insert.mp hh with h | h
  · exact Or.inl h
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp h
    exact Or.inr ⟨j, ne_of_mem_erase hj, rfl⟩

theorem edge_shape (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (cover : ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y) :
    ∀ ⦃x y⦄, H.Adj x y →
      (∃ i j, i ≠ j ∧ x = c i ∧ y = c j) ∨
      (∃ i, x = c i ∧ y = l i) ∨
      (∃ i, x = l i ∧ y = c i) := by
  intro x y h
  rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rcases neighbors G c l sep clique spoke cap i y (hHG h) with hh | ⟨j,hj,hh⟩
    · exact Or.inr (Or.inl ⟨i,rfl,hh⟩)
    · exact Or.inl ⟨i,j,hj.symm,rfl,hh⟩
  · rcases neighbors G c l sep clique spoke cap i x (hHG h).symm with hh | ⟨j,hj,hh⟩
    · exact Or.inr (Or.inr ⟨i,hh,rfl⟩)
    · exact Or.inl ⟨j,i,hj,hh,rfl⟩

#print axioms neighbors
#print axioms edge_shape

def Strong (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v

theorem cover_of_leaf_bound (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v)
    (leafBound : ∀ ⦃x⦄, ¬ Core c x → ∀ i j, G.Adj x (l i) → G.Adj x (l j) → i = j) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let same (z : V) := (univ : Finset (Fin 7)).filter fun i => z = l i
  let sees (z : V) := (univ : Finset (Fin 7)).filter fun i => G.Adj z (l i)
  have hsame (z : V) : (same z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact l.injective ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hsees (z : V) (hz : ¬ Core c z) : (sees z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact leafBound hz i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have endpoint (z : V) (hz : ¬ Core c z) (i : Fin 7) (hzi : G.Adj z (c i)) :
      z = l i := by
    rcases neighbors G c l sep clique (fun i => hHG (spoke i)) cap i z hzi.symm with hh | ⟨j, _, hj⟩
    · exact hh
    · exact (hz ⟨j,hj⟩).elim
  have hs : (univ : Finset (Fin 7)) ⊆ (same x ∪ sees x) ∪ (same y ∪ sees y) := by
    intro i _
    have hs := strong h (spoke i)
    simp only [mem_union, same, sees, mem_filter, mem_univ, true_and]
    rcases hs with hi | hi | hi | hi | hi | hi | hi | hi
    · exact (hx ⟨i,hi⟩).elim
    · exact Or.inl (Or.inl hi)
    · exact (hy ⟨i,hi⟩).elim
    · exact Or.inr (Or.inl hi)
    · exact Or.inl (Or.inl (endpoint x hx i hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl (endpoint y hy i hi))
    · exact Or.inr (Or.inr hi)
  have htot := card_le_card hs
  have hi := card_union_le (same x ∪ sees x) (same y ∪ sees y)
  have hj := card_union_le (same x) (sees x)
  have hk := card_union_le (same y) (sees y)
  have h1 := hsame x
  have h2 := hsame y
  have h3 := hsees x hx
  have h4 := hsees y hy
  rw [card_univ, Fintype.card_fin] at htot
  omega

#print axioms cover_of_leaf_bound

theorem core_perm (i j : Fin 7) (h : i ≠ j) :
    ∃ p : Fin 7 ≃ Fin 7, p 0 = i ∧ p 4 = j := by
  let a := Equiv.swap (0 : Fin 7) i
  let k := a.symm j
  have ha : a 0 = i := Equiv.swap_apply_left 0 i
  have hk : k ≠ 0 := by
    intro hh
    have hj : j = a 0 := by change a.symm j = 0 at hh; simpa using congrArg a hh
    exact h (ha.symm.trans hj.symm)
  have h40 : (0 : Fin 7) ≠ 4 := by decide
  refine ⟨(Equiv.swap 4 k).trans a, ?_, ?_⟩
  · change a (Equiv.swap 4 k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne h40 hk.symm, ha]
  · change a (Equiv.swap 4 k 4) = j
    rw [Equiv.swap_apply_left]
    exact a.apply_symm_apply j

theorem ambient_cycle (v : Fin 8 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

theorem sees_one_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (l i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0,h4⟩ := core_perm i j h
  let v : Fin 8 → V := ![x, l i, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), l j]
  have neq (k t : Fin 7) (hkt : k ≠ t) : c (p k) ≠ c (p t) := by
    intro he
    exact hkt (p.injective (c.injective he))
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxi : x ≠ l i := hi.ne
  have hxj : x ≠ l j := hj.ne
  have hl : l i ≠ l j := fun e => h (l.injective e)
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, hxi, hxj, hl, Ne.symm hxi, Ne.symm hxj, Ne.symm hl, nox, sep,
        fun k m => (sep k m).symm, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · exact hi
  · simpa [v, h0] using (spoke i).symm
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · simpa [v, h4] using spoke j
  · exact hj.symm

#print axioms sees_one_leaf

theorem cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y :=
  cover_of_leaf_bound G H c l hHG sep clique spoke cap strong
    (fun {_} => sees_one_leaf G c l sep clique (fun i => hHG (spoke i)) free)

#print axioms cover

theorem core_perm_at (i j t : Fin 7) (h : i ≠ j) (ht : t ≠ 0) :
    ∃ p : Fin 7 ≃ Fin 7, p 0 = i ∧ p t = j := by
  let a := Equiv.swap (0 : Fin 7) i
  let k := a.symm j
  have ha : a 0 = i := Equiv.swap_apply_left 0 i
  have hk : k ≠ 0 := by
    intro hh
    have hj : j = a 0 := by change a.symm j = 0 at hh; simpa using congrArg a hh
    exact h (ha.symm.trans hj.symm)
  refine ⟨(Equiv.swap t k).trans a, ?_, ?_⟩
  · change a (Equiv.swap t k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne ht.symm hk.symm, ha]
  · change a (Equiv.swap t k t) = j
    rw [Equiv.swap_apply_left]
    exact a.apply_symm_apply j

theorem two_cores (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (c i)) (hj : G.Adj x (c j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 6 h (by decide)
  let v : Fin 8 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), c (p 5), c (p 6)]
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · exact adjP 4 5 (by decide)
  · exact adjP 5 6 (by decide)
  · simpa [v, ht] using hj.symm

theorem core_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (c i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 5 h (by decide)
  let v : Fin 8 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), c (p 5), l j]
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxj : x ≠ l j := hj.ne
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, hxj, Ne.symm hxj, sep, fun k m => (sep k m).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · exact adjP 4 5 (by decide)
  · simpa [v, ht] using spoke j
  · exact hj.symm

def Meets (x : V) (i : Fin 7) : Prop := G.Adj x (c i) ∨ G.Adj x (l i)

theorem at_most_one_pair (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : Meets G c l x i) (hj : Meets G c l x j) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact two_cores G c l sep clique spoke free hx i j hi hj
  · exact core_leaf G c l sep clique spoke free hx i j hi hj
  · exact (core_leaf G c l sep clique spoke free hx j i hj hi).symm
  · exact sees_one_leaf G c l sep clique spoke free hx i j hi hj

theorem unbounded_cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let C (z : V) := (univ : Finset (Fin 7)).filter (Meets G c l z)
  have cardC (z : V) (hz : ¬ Core c z) : (C z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact at_most_one_pair G c l sep clique (fun i => hHG (spoke i)) free hz i j
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hits : (univ : Finset (Fin 7)) ⊆ C x ∪ C y := by
    intro i _
    have hs := strong h (spoke i)
    simp only [mem_union, C, mem_filter, mem_univ, true_and]
    rcases hs with hi | hi | hi | hi | hi | hi | hi | hi
    · exact (hx ⟨i,hi⟩).elim
    · exact Or.inl (Or.inl (hi ▸ (hHG (spoke i)).symm))
    · exact (hy ⟨i,hi⟩).elim
    · exact Or.inr (Or.inl (hi ▸ (hHG (spoke i)).symm))
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hsize := card_le_card hits
  rw [card_univ, Fintype.card_fin] at hsize
  have hlim := card_union_le (C x) (C y)
  have hcx := cardC x hx
  have hcy := cardC y hy
  omega

#print axioms at_most_one_pair
#print axioms unbounded_cover

end Hairy7Rigid
