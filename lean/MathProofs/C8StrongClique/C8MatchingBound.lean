import MathProofs.C8StrongClique.C8Skeleton

/-! The seven-pair seed forces a seven-vertex cover of the selected edges. -/

open Finset

namespace Hairy7Rigid

variable {V : Type} (G H : SimpleGraph V)
variable (c l : Fin 7 ↪ V)

def Core (v : V) : Prop := ∃ i, v = c i

def Strong (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v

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

theorem two_cores
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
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
  · exact two_cores G c clique free hx i j hi hj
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

end Hairy7Rigid

namespace C8Skeleton

theorem vertex_cover_blocks_matching {V : Type} {k m : Nat}
    (core : Fin k → V) (endpoint : Fin m → Bool → V)
    (distinct : Function.Injective (fun z : Fin m × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin m, ∃ b : Bool, ∃ j : Fin k, endpoint i b = core j) :
    m ≤ k := by
  classical
  choose side row h using covers
  have inj : Function.Injective row := by
    intro a b hh
    have E : endpoint a (side a) = endpoint b (side b) := by rw [h a, h b, hh]
    have hpair : (a, side a) = (b, side b) := distinct E
    exact congrArg Prod.fst hpair
  simpa using Fintype.card_le_of_injective row inj

theorem seven_cover_blocks_eight {V : Type}
    (core : Fin 7 → V) (endpoint : Fin 8 → Bool → V)
    (distinct : Function.Injective (fun z : Fin 8 × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin 8, ∃ b : Bool, ∃ j : Fin 7, endpoint i b = core j) :
    False := by
  have h := vertex_cover_blocks_matching core endpoint distinct covers
  norm_num at h

end C8Skeleton

namespace C8Skeleton

theorem no_strong_matching_eight {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (endpoint : Fin 8 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 8 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true)) : False := by
  let pair (i : Nat) : Fin 8 × Bool :=
    (⟨(i/2)%8,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 14 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 8 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%8 = (j/2)%8 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<8),Nat.mod_eq_of_lt (by omega : j/2<8)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 7) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt (by omega : j < 8)] using hedge ⟨j,by omega⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 7 ↪ V := ⟨c,ci⟩
  let le : Fin 7 ↪ V := ⟨l,li⟩
  have cv := Hairy7Rigid.unbounded_cover G H ce le sub sep cl spoke free strong
  apply seven_cover_blocks_eight c endpoint disjoint
  intro i
  rcases cv (hedge i) with h | h
  · obtain ⟨j,h⟩ := h
    exact ⟨false,j,h⟩
  · obtain ⟨j,h⟩ := h
    exact ⟨true,j,h⟩

end C8Skeleton

namespace C8CoreCount
open Finset

/-- A seven-clique covering all edges of H yields the sharp C8 bound by counting
incident ambient edges, without requiring the seven-clique edges in H. -/
theorem card_edges_le {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 7 ↪ V) (Δ : ℕ)
    (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (hd : 6 ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = c i) ∨ (∃ i, y = c i)) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  classical
  let internal := ((univ : Finset (Fin 7)).product univ).filter fun ij => ij.1 < ij.2
  have h21 : internal.card = 21 := by decide
  let EI : Finset (Sym2 V) := internal.image fun ij => s(c ij.1, c ij.2)
  have cardI : EI.card ≤ 21 := Finset.card_image_le.trans_eq h21
  let outside (i : Fin 7) :=
    (G.neighborFinset (c i)).filter fun x => ¬ ∃ j, x = c j
  have countOutside (i : Fin 7) : (outside i).card ≤ Δ - 6 := by
    let inside := (G.neighborFinset (c i)).filter fun x => ∃ j, x = c j
    let K := ((univ : Finset (Fin 7)).erase i).map c
    have Kcard : K.card = 6 := by
      rw [show K = ((univ : Finset (Fin 7)).erase i).map c from rfl,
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
  let Q := (univ : Finset (Fin 7)).sigma outside
  let EO : Finset (Sym2 V) := Q.image fun t => s(c t.1, t.2)
  have cardO : EO.card ≤ 7 * (Δ - 6) := by
    apply Finset.card_image_le.trans
    rw [show Q = (univ : Finset (Fin 7)).sigma outside from rfl, card_sigma]
    calc
      _ ≤ ∑ _i : Fin 7, (Δ - 6) := Finset.sum_le_sum fun i _ => countOutside i
      _ = _ := by simp
  have dist (x : V) (i : Fin 7) (hx : ¬ ∃ j, x = c j)
      (h : G.Adj (c i) x) : s(c i,x) ∈ EO := by
    exact mem_image.mpr ⟨⟨i,x⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hx⟩⟩, rfl⟩
  have both (i j : Fin 7) (h : G.Adj (c i) (c j)) : s(c i,c j) ∈ EI := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt⟩, rfl⟩
    · exact (h.ne rfl).elim
    · rw [Sym2.eq_swap]
      exact mem_image.mpr ⟨(j,i), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt⟩, rfl⟩
  have subset : H.edgeFinset ⊆ EI ∪ EO := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · by_cases hy : ∃ j, y = c j
        · obtain ⟨j,rfl⟩ := hy
          exact mem_union.mpr (Or.inl (both i j (sub h)))
        · exact mem_union.mpr (Or.inr (dist y i hy (sub h)))
      · by_cases hx : ∃ j, x = c j
        · obtain ⟨j,rfl⟩ := hx
          exact mem_union.mpr (Or.inl (both j i (sub h)))
        · rw [Sym2.eq_swap]
          exact mem_union.mpr (Or.inr (dist x i hx (sub h).symm))
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le EI EO
  omega

end C8CoreCount

namespace C8Skeleton

theorem card_edges_le_of_matching_seven {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (endpoint : Fin 7 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 7 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true))
    (Δ : ℕ) (hd : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  let pair (i : Nat) : Fin 7 × Bool :=
    (⟨(i/2)%7,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 14 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 7 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%7 = (j/2)%7 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<7),Nat.mod_eq_of_lt (by omega : j/2<7)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 7) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt hj] using hedge ⟨j,hj⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 7 ↪ V := ⟨c,ci⟩
  let le : Fin 7 ↪ V := ⟨l,li⟩
  have cv := Hairy7Rigid.unbounded_cover G H ce le sub sep cl spoke free strong
  exact C8CoreCount.card_edges_le G H ce Δ sub cl (fun i => cap (ce i)) hd
    (by intro x y h; exact cv h)

end C8Skeleton
