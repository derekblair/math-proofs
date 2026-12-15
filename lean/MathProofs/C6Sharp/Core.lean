import MathProofs.C6Sharp.Scaffolds
import Mathlib.Data.Fin.VecNotation

/-! The five-pair scaffold forces a cover by the five vertices of its complete core. -/

open Finset

namespace C6HairyFiveCover

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj]
variable (c l : Fin 5 ↪ V)

def Core (v : V) : Prop := ∃ i, v = c i
def Strong (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ambient_cycle (v : Fin 6 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 6, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 6)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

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

theorem sees_one_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (l i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0,h2⟩ := core_perm_at i j 2 h (by decide)
  let v : Fin 6 → V := ![x, l i, c (p 0), c (p 1), c (p 2), l j]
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
  · simpa [v, h2] using spoke j
  · exact hj.symm

theorem two_cores (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (c i)) (hj : G.Adj x (c j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 4 h (by decide)
  let v : Fin 6 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4)]
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩

  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · simpa [v, ht] using hj.symm

theorem core_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (c i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 3 h (by decide)
  let v : Fin 6 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), l j]
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxj : x ≠ l j := hj.ne
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, hxj, Ne.symm hxj, sep, fun k m => (sep k m).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · simpa [v, ht] using spoke j
  · exact hj.symm

def Meets (x : V) (i : Fin 5) : Prop := G.Adj x (c i) ∨ G.Adj x (l i)

theorem at_most_one_pair (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : Meets G c l x i) (hj : Meets G c l x j) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact two_cores G c l sep clique spoke free hx i j hi hj
  · exact core_leaf G c l sep clique spoke free hx i j hi hj
  · exact (core_leaf G c l sep clique spoke free hx j i hj hi).symm
  · exact sees_one_leaf G c l sep clique spoke free hx i j hi hj

theorem unbounded_cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let C (z : V) := (univ : Finset (Fin 5)).filter (Meets G c l z)
  have cardC (z : V) (hz : ¬ Core c z) : (C z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact at_most_one_pair G c l sep clique (fun i => hHG (spoke i)) free hz i j
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hits : (univ : Finset (Fin 5)) ⊆ C x ∪ C y := by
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

end C6HairyFiveCover
namespace C6CoreCount
open Finset

/-- A five-clique covering all edges of H yields the sharp C6 bound by counting
incident ambient edges, without requiring the five-clique edges in H. -/
theorem card_edges_le {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 5 ↪ V) (Δ : ℕ)
    (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (hd : 4 ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = c i) ∨ (∃ i, y = c i)) :
    H.edgeFinset.card ≤ 5 * Δ - 10 := by
  classical
  let internal := ((univ : Finset (Fin 5)).product univ).filter fun ij => ij.1 < ij.2
  have h10 : internal.card = 10 := by decide
  let EI : Finset (Sym2 V) := internal.image fun ij => s(c ij.1, c ij.2)
  have cardI : EI.card ≤ 10 := Finset.card_image_le.trans_eq h10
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

end C6CoreCount

namespace C6Skeleton

theorem card_edges_le_of_matching_five {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    (endpoint : Fin 5 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 5 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true))
    (Δ : ℕ) (hd : 4 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ) :
    H.edgeFinset.card ≤ 5 * Δ - 10 := by
  let pair (i : Nat) : Fin 5 × Bool :=
    (⟨(i/2)%5,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 10 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 5 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%5 = (j/2)%5 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<5),Nat.mod_eq_of_lt (by omega : j/2<5)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 5) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt hj] using hedge ⟨j,hj⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 5 ↪ V := ⟨c,ci⟩
  let le : Fin 5 ↪ V := ⟨l,li⟩
  have cv := C6HairyFiveCover.unbounded_cover G H ce le sub sep cl spoke free strong
  exact C6CoreCount.card_edges_le G H ce Δ sub cl (fun i => cap (ce i)) hd
    (by intro x y h; exact cv h)

end C6Skeleton
