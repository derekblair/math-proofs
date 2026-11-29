import C8MatchingBound

namespace Hairy5Rigid
open C8Skeleton

variable {V : Type*} (G H : SimpleGraph V) (c l : Fin 5 ↪ V)

theorem core_perm_at (i j t : Fin 5) (h : i ≠ j) (ht : t ≠ 0) :
    ∃ p : Fin 5 ≃ Fin 5, p 0 = i ∧ p t = j := by
  let a := Equiv.swap (0 : Fin 5) i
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

abbrev Core (c : Fin 5 ↪ V) (v : V) := ∃ i, v = c i

theorem sees_one_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (l i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0,h4⟩ := core_perm_at i j 4 h (by decide)
  let v : Fin 8 → V := ![x, l i, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), l j]
  have neq (k t : Fin 5) (hkt : k ≠ t) : c (p k) ≠ c (p t) := by
    intro he
    exact hkt (p.injective (c.injective he))
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩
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
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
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


set_option maxHeartbeats 1200000 in
theorem exterior_leaf_unique (sub : H ≤ G)
    (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (noCross : ∀ i j, i ≠ j → ¬ G.Adj (l i) (c j))
    (noLeaves : ∀ i j, ¬ G.Adj (l i) (l j))
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (strong : StrongEdges G H)
    {x y : V} (hx : ∀ i, x ≠ c i) (hy : ∀ i, y ≠ c i)
    (i j : Fin 5) (hi : H.Adj (l i) x) (hj : H.Adj (l j) y) :
    x = y ∧ i = j := by
  have leaves (a : Fin 5) (u : V) (edge : H.Adj (l a) u) (b : Fin 5) : u ≠ l b := by
    intro e
    exact noLeaves a b (e ▸ sub edge)
  have hit (a : Fin 5) (u : V) (hu : ∀ b, u ≠ c b) (edge : H.Adj (l a) u)
      (b : Fin 5) (hne : a ≠ b) : G.Adj u (c b) := by
    rcases strong edge (spoke b) with h | h | h | h | h | h | h | h
    · exact ((sep b a).symm h).elim
    · exact (hne (l.injective h)).elim
    · exact (hu _ h).elim
    · exact (leaves a u edge b h).elim
    · exact (noCross a b hne h).elim
    · exact (noLeaves a b h).elim
    · exact h
    · exact (hne (sees_one_leaf G c l sep clique (fun t => sub (spoke t)) free
        (fun ⟨t,e⟩ => hu t e) a b (sub edge).symm h)).elim
  have hlx : ∀ k, x ≠ l k := leaves i x hi
  have hly : ∀ k, y ≠ l k := leaves j y hj
  by_cases xy : x = y
  · subst y
    exact ⟨rfl,sees_one_leaf G c l sep clique (fun t => sub (spoke t)) free
      (fun ⟨t,e⟩ => hx t e) i j (sub hi).symm (sub hj).symm⟩
  exfalso
  apply free
  by_cases ij : i = j
  · subst j
    let p : Fin 5 ≃ Fin 5 := Equiv.swap 0 i
    have p0 : p 0 = i := Equiv.swap_apply_left 0 i
    have no0 (k : Fin 5) (kn : k ≠ 0) : i ≠ p k := by
      rw [← p0]
      exact fun e => kn (p.injective e).symm
    have pc (a b : Fin 5) (ab : a ≠ b) := clique (p a) (p b) (fun e => ab (p.injective e))
    let v : Fin 8 → V := ![x, l i, y, c (p 1), c (p 0), c (p 2), c (p 3), c (p 4)]
    have vinj : Function.Injective v := by
      intro a b e
      fin_cases a <;> fin_cases b <;>
        simp [v, xy, Ne.symm xy, hlx, hly, hx, hy, sep, fun a b => (sep a b).symm,
          fun a => (hlx a).symm, fun a => (hly a).symm, fun a => (hx a).symm,
          fun a => (hy a).symm, c.injective.eq_iff, p.injective.eq_iff] at e ⊢
    apply ambient_cycle G v vinj
    intro k
    fin_cases k
    · exact (sub hi).symm
    · exact sub hj
    · exact hit i y hy hj (p 1) (no0 1 (by decide))
    · exact pc 1 0 (by decide)
    · exact pc 0 2 (by decide)
    · exact pc 2 3 (by decide)
    · exact pc 3 4 (by decide)
    · exact (hit i x hx hi (p 4) (no0 4 (by decide))).symm
  · obtain ⟨p,p0,p2⟩ := core_perm_at i j 2 ij (by decide)
    have no0 (k : Fin 5) (kn : k ≠ 0) : i ≠ p k := by
      rw [← p0]
      exact fun e => kn (p.injective e).symm
    have pc (a b : Fin 5) (ab : a ≠ b) := clique (p a) (p b) (fun e => ab (p.injective e))
    let v : Fin 8 → V := ![x, l i, c (p 0), y, c (p 1), c (p 2), c (p 3), c (p 4)]
    have vinj : Function.Injective v := by
      intro a b e
      fin_cases a <;> fin_cases b <;>
        simp [v, xy, Ne.symm xy, hlx, hly, hx, hy, sep, fun a b => (sep a b).symm,
          fun a => (hlx a).symm, fun a => (hly a).symm, fun a => (hx a).symm,
          fun a => (hy a).symm, c.injective.eq_iff, p.injective.eq_iff] at e ⊢
    apply ambient_cycle G v vinj
    intro k
    fin_cases k
    · exact (sub hi).symm
    · simpa [v,p0] using (sub (spoke i)).symm
    · simpa [v,p0] using (hit j y hy hj i (Ne.symm ij)).symm
    · exact hit j y hy hj (p 1) (by rw [← p2]; exact fun h => (by decide : (2 : Fin 5) ≠ 1) (p.injective h))
    · exact pc 1 2 (by decide)
    · exact pc 2 3 (by decide)
    · exact pc 3 4 (by decide)
    · exact (hit i x hx hi (p 4) (no0 4 (by decide))).symm

#print axioms exterior_leaf_unique
open Finset

/-- A seven-clique covering all edges of H yields the sharp C8 bound by counting
incident ambient edges, without requiring the seven-clique edges in H. -/
theorem count_with_exception {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 5 ↪ V) (Δ : ℕ)
    (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (hd : 4 ≤ Δ)
    (X : Finset (Sym2 V)) (xcard : X.card ≤ 1)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = c i) ∨ (∃ i, y = c i) ∨ s(x,y) ∈ X) :
    H.edgeFinset.card ≤ 5 * Δ - 9 := by
  classical
  let internal := ((univ : Finset (Fin 5)).product univ).filter fun ij => ij.1 < ij.2
  have h21 : internal.card = 10 := by decide
  let EI : Finset (Sym2 V) := internal.image fun ij => s(c ij.1, c ij.2)
  have cardI : EI.card ≤ 10 := Finset.card_image_le.trans_eq h21
  let outside (i : Fin 5) :=
    (G.neighborFinset (c i)).filter fun x => ¬ ∃ j, x = c j
  have countOutside (i : Fin 5) : (outside i).card ≤ Δ - 4 := by
    let inside := (G.neighborFinset (c i)).filter fun x => ∃ j, x = c j
    let K := ((univ : Finset (Fin 5)).erase i).map c
    have Kcard : K.card = 4 := by
      rw [show K = ((univ : Finset (Fin 5)).erase i).map c from rfl,
        card_map, card_erase_of_mem (mem_univ i)]
      simp
    have Ksub : K ⊆ inside := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (clique i j (ne_of_mem_erase hj).symm), ⟨j, rfl⟩⟩
    have hlow := card_le_card Ksub
    rw [Kcard] at hlow
    have hsum : inside.card + (outside i).card = G.degree (c i) :=
      card_filter_add_card_filter_not (fun x : V => ∃ j, x = c j)
    have hcap := cap i
    omega
  let Q := (univ : Finset (Fin 5)).sigma outside
  let EO : Finset (Sym2 V) := Q.image fun t => s(c t.1, t.2)
  have cardO : EO.card ≤ 5 * (Δ - 4) := by
    apply Finset.card_image_le.trans
    rw [show Q = (univ : Finset (Fin 5)).sigma outside from rfl, card_sigma]
    calc
      _ ≤ ∑ _i : Fin 5, (Δ - 4) := Finset.sum_le_sum fun i _ => countOutside i
      _ = _ := by simp
  have dist (x : V) (i : Fin 5) (hx : ¬ ∃ j, x = c j)
      (h : G.Adj (c i) x) : s(c i,x) ∈ EO := by
    exact mem_image.mpr ⟨⟨i,x⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hx⟩⟩, rfl⟩
  have both (i j : Fin 5) (h : G.Adj (c i) (c j)) : s(c i,c j) ∈ EI := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt⟩, rfl⟩
    · exact (h.ne rfl).elim
    · rw [Sym2.eq_swap]
      exact mem_image.mpr ⟨(j,i), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt⟩, rfl⟩
  have subset : H.edgeFinset ⊆ (EI ∪ EO) ∪ X := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hx
      · apply mem_union.mpr; left
        by_cases hy : ∃ j, y = c j
        · obtain ⟨j,rfl⟩ := hy
          exact mem_union.mpr (Or.inl (both i j (sub h)))
        · exact mem_union.mpr (Or.inr (dist y i hy (sub h)))
      · apply mem_union.mpr; left
        by_cases hx : ∃ j, x = c j
        · obtain ⟨j,rfl⟩ := hx
          exact mem_union.mpr (Or.inl (both j i (sub h)))
        · rw [Sym2.eq_swap]
          exact mem_union.mpr (Or.inr (dist x i hx (sub h).symm))
      · exact mem_union.mpr (Or.inr hx)
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le EI EO
  have hv := Finset.card_union_le (EI ∪ EO) X
  omega


theorem edge_count (V : Type*) [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c l : Fin 5 ↪ V)
    (Δ : ℕ) (sub : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (noCross : ∀ i j, i ≠ j → ¬ G.Adj (l i) (c j))
    (noLeaves : ∀ i j, ¬ G.Adj (l i) (l j))
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (strong : StrongEdges G H) (cap : ∀ i, G.degree (c i) ≤ Δ) (hd : 4 ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y ∨ Core l x ∨ Core l y) :
    H.edgeFinset.card ≤ 5 * Δ - 9 := by
  classical
  by_cases hn : ∃ (i : Fin 5) (u : V), ¬ Core c u ∧ H.Adj (l i) u
  · obtain ⟨i,u,hu,hi⟩ := hn
    apply count_with_exception G H c Δ sub clique cap hd {s(l i,u)} (by simp)
    intro x y h
    rcases cover h with h | h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases cy : Core c y
      · exact Or.inr (Or.inl cy)
      · obtain ⟨rfl,rfl⟩ := exterior_leaf_unique G H c l sub sep clique spoke
          noCross noLeaves free strong (fun t e => hu ⟨t,e⟩) (fun t e => cy ⟨t,e⟩) i j hi h
        exact Or.inr (Or.inr (by simp))
    · by_cases cx : Core c x
      · exact Or.inl cx
      · obtain ⟨rfl,rfl⟩ := exterior_leaf_unique G H c l sub sep clique spoke
          noCross noLeaves free strong (fun t e => hu ⟨t,e⟩) (fun t e => cx ⟨t,e⟩) i j hi h.symm
        exact Or.inr (Or.inr (by rw [Sym2.eq_swap]; simp))
  · apply count_with_exception G H c Δ sub clique cap hd ∅ (by simp)
    intro x y h
    rcases cover h with h | h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases cy : Core c y
      · exact Or.inr (Or.inl cy)
      · exact (hn ⟨j,y,cy,h⟩).elim
    · by_cases cx : Core c x
      · exact Or.inl cx
      · exact (hn ⟨j,x,cx,h.symm⟩).elim

#print axioms count_with_exception
#print axioms edge_count

end Hairy5Rigid
