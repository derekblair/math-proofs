import MathProofs.Sheehan.WeakDomination
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Defs

/-!
# Vertex connectivity of the squared-cycle lift

A component after at most three vertex deletions must meet every block.
In a block it meets, charge each port outside the component to a local
deletion. In a block it misses, charge just the deleted ports. A seam
crossing between these two kinds of blocks has a charged endpoint, but
every proper cut of the squared cycle has at least four seams. Applying
this argument to two components would force both to occupy an intact block.
-/

namespace Sheehan.WeakDomination

open Finset

/-- The external vertex boundary inside a single block. -/
private def boundary (f : Fin 8 → Bool) : Finset (Fin 8) :=
  univ.filter fun b => f b = false ∧ ∃ a, f a = true ∧ localAdjBool a b = true

/-- The 255 nonempty subsets of a block all obey the same boundary inequality. -/
private theorem block_check :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      bool8Nonempty b0 b1 b2 b3 b4 b5 b6 b7 = true →
      let f := bool8Fun b0 b1 b2 b3 b4 b5 b6 b7
      (blockPorts.filter fun p => f p = false).card ≤ (boundary f).card := by
  decide

theorem block_port_boundary (f : Fin 8 → Bool) (a : Fin 8) (ha : f a = true) :
    (blockPorts.filter fun p => f p = false).card ≤
      (univ.filter fun b => f b = false ∧ ∃ x, f x = true ∧ localAdjBool x b = true).card := by
  have h := block_check _ _ _ _ _ _ _ _ (bool8Nonempty_of_true f a ha)
  rw [bool8Fun_eq] at h
  exact h

private def changeBit (a b : Bool) : ℕ := if a = b then 0 else 1

section Cycle

open scoped Fin.CommRing

variable {n : ℕ} [NeZero n] (c : Fin n → Bool)

private def changes (d : Fin n) : ℕ := ∑ i, changeBit (c i) (c (i + d))

/-- Every translation, even one with several orbits, changes colour an even number of times. -/
private lemma changes_even (d : Fin n) : Even (changes c d) := by
  let up (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
  have step (a b : Bool) : changeBit a b + b.toNat = up a b + up a b + a.toNat := by
    cases a <;> cases b <;> rfl
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun i _ => step (c i) (c (i + d)))
  have hs : (∑ i, (c (i + d)).toNat) = ∑ i, (c i).toNat :=
    Equiv.sum_comp (Equiv.addRight d) (fun i => (c i).toNat)
  simp only [sum_add_distrib, hs] at h
  exact ⟨∑ i, up (c i) (c (i + d)), Nat.add_right_cancel h⟩

private lemma changes_neg (d : Fin n) : changes c (-d) = changes c d := by
  unfold changes
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => changeBit (c i) (c (i + -d)))]
  apply sum_congr rfl
  intro i _
  change changeBit (c (i + d)) (c (i + d + -d)) = _
  simp only [add_neg_cancel_right]
  simp [changeBit, eq_comm]

private lemma constant_of_step (h : ∀ i, c (i + 1) = c i) (i j : Fin n) : c i = c j := by
  have hcast (a : ℕ) : c (a : Fin n) = c 0 := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.cast_succ, h, ih]
  simpa using (hcast i.val).trans (hcast j.val).symm

omit [NeZero n] in
private lemma same_of_no_change (d : Fin n) (h : changes c d = 0) (i : Fin n) :
    c (i + d) = c i := by
  have hi : changeBit (c i) (c (i + d)) ≤ changes c d :=
    single_le_sum (f := fun j => changeBit (c j) (c (j + d)))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_contra hn
  simp [changeBit, Ne.symm hn, h] at hi

/-- Cyclic steps of length one and two cross any proper cut at least four times. -/
theorem square_cycle_cut (hn : 5 ≤ n) (a b : Fin n) (hab : c a ≠ c b) :
    4 ≤ (∑ i, changeBit (c i) (c (i + 1))) + ∑ i, changeBit (c i) (c (i + 2)) := by
  change 4 ≤ changes c 1 + changes c 2
  have h1 : changes c 1 ≠ 0 := fun h => hab (constant_of_step c (same_of_no_change c 1 h) a b)
  by_cases h2 : changes c 2 = 0
  · have hper := same_of_no_change c 2 h2
    have hind (i : Fin n) : changeBit (c i) (c (i + 1)) = 1 := by
      have heq : c i ≠ c (i + 1) := by
        intro he
        have hstep (j : Fin n) : changeBit (c (j + 1)) (c (j + 1 + 1)) =
            changeBit (c j) (c (j + 1)) := by
          rw [show j + 1 + 1 = j + 2 by rw [add_assoc, one_add_one_eq_two], hper]
          simp [changeBit, eq_comm]
        have hz (t : ℕ) : changeBit (c (i + (t : Fin n))) (c (i + (t : Fin n) + 1)) = 0 := by
          induction t with
          | zero => simp [changeBit, he]
          | succ t ih => rw [Nat.cast_succ, ← add_assoc, hstep, ih]
        apply h1
        unfold changes
        apply sum_eq_zero
        intro j _
        simpa using hz (j - i).val
      exact ite_eq_right heq
    have hcard : changes c 1 = n := by simp [changes, hind]
    omega
  · obtain ⟨x, hx⟩ := changes_even c 1
    obtain ⟨y, hy⟩ := changes_even c 2
    omega

end Cycle

section Lift

variable {k : ℕ} (hk : 1 ≤ k)

private abbrev Block (k : ℕ) := Fin (5 * k)
private abbrev Vertex (k : ℕ) := Block k × Fin 8
private def ports (k : ℕ) : Finset (Vertex k) := univ ×ˢ blockPorts

private lemma seam_sum (f : Vertex k → ℕ) :
    ∑ x ∈ ports k, f (obsSeam k hk x) = ∑ x ∈ ports k, f x := by
  have hm (x : Vertex k) (h : x ∈ ports k) : obsSeam k hk x ∈ ports k :=
    mem_product.mpr ⟨mem_univ _, obsSeam_port hk x.1 (mem_product.mp h).2⟩
  have hi (x : Vertex k) (h : x ∈ ports k) : obsSeam k hk (obsSeam k hk x) = x :=
    obsSeam_invol hk x.1 (mem_product.mp h).2
  exact sum_bij' (fun x _ => obsSeam k hk x) (fun x _ => obsSeam k hk x)
    hm hm hi hi (fun _ _ => rfl)

private lemma seam_cut (c : Block k → Bool) (a b : Block k) (hne : c a ≠ c b) :
    8 ≤ ∑ x ∈ ports k, changeBit (c x.1) (c (obsSeam k hk x).1) := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have hrow (i : Block k) :
      (∑ p ∈ blockPorts, changeBit (c i) (c (obsSeam k hk (i, p)).1)) =
      changeBit (c i) (c (i + -1)) + changeBit (c i) (c (i + 1)) +
        changeBit (c i) (c (i + -2)) + changeBit (c i) (c (i + 2)) := by
    unfold blockPorts
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h0 : (obsSeam k hk (i, 0)).1 = i - 1 := rfl
    have h2 : (obsSeam k hk (i, 2)).1 = i - 2 := rfl
    have h1 : obsSeam k hk (i, 1) =
        if isSwapBlock k i then (i + 2, 2) else (i + 1, 0) := rfl
    have h7 : obsSeam k hk (i, 7) =
        if isSwapBlock k i then (i + 1, 0) else (i + 2, 2) := rfl
    rw [h0, h2, h1, h7, sub_eq_add_neg, sub_eq_add_neg]
    cases isSwapBlock k i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [ports, sum_product]
  simp only [hrow, sum_add_distrib]
  change 8 ≤ changes c (-1) + changes c 1 + changes c (-2) + changes c 2
  rw [changes_neg, changes_neg]
  have h : 4 ≤ changes c 1 + changes c 2 := square_cycle_cut c (by omega) a b hne
  omega

/-- Any set of surviving vertices closed under surviving edges meets every
block, provided it meets at least one. -/
private lemma hits_every_block (D A : Finset (Vertex k)) (hd : D.card ≤ 3)
    (ha : A.Nonempty)
    (hclosed : ∀ x ∈ A, ∀ y, (weakObsGraph k hk).Adj x y → y ∉ D → y ∈ A)
    (j : Block k) : ∃ p, (j, p) ∈ A := by
  let c (i : Block k) := decide (∃ p, (i, p) ∈ A)
  let cost (x : Vertex k) : ℕ :=
    if c x.1 then (if x ∈ A then 0 else 1) else (if x ∈ D then 1 else 0)
  have localBound (i : Block k) :
      (∑ p ∈ blockPorts, cost (i, p)) ≤
      (univ.filter fun p : Fin 8 => (i, p) ∈ D).card := by
    by_cases h : c i = true
    · obtain ⟨a, ha'⟩ := of_decide_eq_true h
      let f (b : Fin 8) := decide ((i, b) ∈ A)
      have hb := block_port_boundary f a (decide_eq_true ha')
      have hcost : (∑ p ∈ blockPorts, cost (i, p)) =
          (blockPorts.filter fun p => f p = false).card := by
        rw [card_filter]
        refine sum_congr rfl (fun p _ => ?_)
        by_cases hp : (i, p) ∈ A <;> simp [cost, f, h, hp]
      rw [hcost]
      apply hb.trans
      apply card_le_card
      intro b hmem
      obtain ⟨hu, hnot, x, hx, hadj⟩ := mem_filter.mp hmem
      refine mem_filter.mpr ⟨hu, ?_⟩
      by_contra hsurv
      have hm := hclosed (i, x) (of_decide_eq_true hx) (i, b) (Or.inl ⟨rfl, hadj⟩) hsurv
      simp [f, hm] at hnot
    · have hx : (∑ p ∈ blockPorts, cost (i, p)) =
          (blockPorts.filter fun p => (i, p) ∈ D).card := by
        rw [card_filter]
        refine sum_congr rfl (fun p _ => ?_)
        simp [cost, h]
      rw [hx]
      exact card_le_card (filter_subset_filter _ (subset_univ blockPorts))
  have htotal : (∑ x ∈ ports k, cost x) ≤ D.card := by
    rw [ports, sum_product]
    apply (sum_le_sum (fun i _ => localBound i)).trans
    have hD : D = univ.filter (fun x : Vertex k => x ∈ D) := by ext; simp
    conv => rhs; rw [hD, card_filter, Fintype.sum_prod_type]
    simp only [card_filter, le_refl]
  have hc (x : Vertex k) (h : x ∈ ports k) :
      changeBit (c x.1) (c (obsSeam k hk x).1) ≤ cost x + cost (obsSeam k hk x) := by
    let y := obsSeam k hk x
    have hadj : (weakObsGraph k hk).Adj x y :=
      Or.inr ⟨(mem_blockPorts_iff _).mp (mem_product.mp h).2, rfl⟩
    have hy (z : Vertex k) (hz : z ∈ A) : c z.1 = true := decide_eq_true ⟨z.2, hz⟩
    change changeBit (c x.1) (c y.1) ≤ cost x + cost y
    by_cases he : c x.1 = c y.1
    · simp [changeBit, he]
    rw [changeBit, ite_eq_right he]
    by_cases hx : x ∈ A
    · have hny : c y.1 ≠ true := fun h' => he ((hy x hx).trans h'.symm)
      have hyd : y ∈ D := by
        by_contra hn
        exact hny (hy y (hclosed x hx y hadj hn))
      simp [cost, hny, hyd]
    by_cases hy' : y ∈ A
    · have hnx : c x.1 ≠ true := fun h' => he (h'.trans (hy y hy').symm)
      have hxd : x ∈ D := by
        by_contra hn
        exact hnx (hy x (hclosed y hy' x hadj.symm hn))
      simp [cost, hnx, hxd]
    simp only [cost, hx, hy', ↓reduceIte]
    cases cx : c x.1 <;> cases cy : c y.1
    · exact (he (cx.trans cy.symm)).elim
    · simp
    · simp
    · exact (he (cx.trans cy.symm)).elim
  obtain ⟨x, hx⟩ := ha
  by_contra hmiss
  have hne : c x.1 ≠ c j := by
    have ht : c x.1 = true := decide_eq_true ⟨x.2, hx⟩
    simp [ht, show c j = false from decide_eq_false hmiss]
  have h := (seam_cut hk c _ _ hne).trans (sum_le_sum hc)
  rw [sum_add_distrib, seam_sum hk cost] at h
  omega

end Lift

/-- A finite graph is four-vertex-connected if it has at least five vertices
and deleting any set of at most three vertices leaves a connected graph. -/
def FourVertexConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  5 ≤ Fintype.card V ∧ ∀ D : Finset V, D.card ≤ 3 → (G.induce {x | x ∉ D}).Connected

/-- The fixed graph supporting the exponential family is four-vertex-connected. -/
theorem weakObsGraph_fourVertexConnected (k : ℕ) (hk : 1 ≤ k) :
    FourVertexConnected (weakObsGraph k hk) := by
  classical
  refine ⟨by simp only [Fintype.card_prod, Fintype.card_fin]; omega, ?_⟩
  intro D hd
  have hlt : (D.image Prod.fst).card < (univ : Finset (Fin (5 * k))).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
  have intact (p : Fin 8) : (j, p) ∉ D := fun h => hj (mem_image_of_mem Prod.fst h)
  let W : Set (Fin (5 * k) × Fin 8) := {x | x ∉ D}
  let H := (weakObsGraph k hk).induce W
  let root : W := ⟨(j, 0), intact 0⟩
  apply H.connected_iff_exists_forall_reachable.mpr
  refine ⟨root, fun x => ?_⟩
  let A := univ.filter fun y => ∃ h : y ∈ W, H.Reachable x ⟨y, h⟩
  have ha : A.Nonempty := ⟨x.val, mem_filter.mpr ⟨mem_univ _, x.property, .refl _⟩⟩
  have hc : ∀ v ∈ A, ∀ w, (weakObsGraph k hk).Adj v w → w ∉ D → w ∈ A := by
    intro v hv w hadj hw
    obtain ⟨_, hv', hr⟩ := mem_filter.mp hv
    have he : H.Adj ⟨v, hv'⟩ ⟨w, hw⟩ := hadj
    exact mem_filter.mpr ⟨mem_univ _, hw, hr.trans he.reachable⟩
  obtain ⟨a, ha'⟩ := hits_every_block hk D A hd ha hc j
  let f (p : Fin 8) := decide ((j, p) ∈ A)
  have hb := block_port_boundary f a (decide_eq_true ha')
  have hempty : (univ.filter fun b => f b = false ∧
      ∃ z, f z = true ∧ localAdjBool z b = true) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b h
    obtain ⟨_, hn, z, hz, hadj⟩ := mem_filter.mp h
    have hm := hc (j, z) (of_decide_eq_true hz) (j, b) (Or.inl ⟨rfl, hadj⟩) (intact b)
    simp [f, hm] at hn
  rw [hempty, card_empty] at hb
  have hm : (j, 0) ∈ A := by
    by_contra hn
    have hp : 0 ∈ blockPorts.filter (fun p => f p = false) :=
      mem_filter.mpr ⟨by decide, decide_eq_false hn⟩
    exact (Nat.not_lt_of_ge hb) (card_pos.mpr ⟨_, hp⟩)
  obtain ⟨_, _, hr⟩ := mem_filter.mp hm
  exact hr.symm

/-- Connectivity and all the cycle witnesses refer to the same graph. -/
theorem connected_exp_weak_dom_obstructions (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k) × Fin 8)) (𝒞 : Finset (Finset (Sym2 (Fin (5 * k) × Fin 8)))),
      Fintype.card (Fin (5 * k) × Fin 8) = 40 * k ∧
      IsFourRegularSimple G ∧ FourVertexConnected G ∧ 𝒞.card = 7 ^ k ∧
      ∀ R ∈ 𝒞, IsHamiltonCycleEdges G R ∧ ∀ S : Finset (Fin (5 * k) × Fin 8), ¬ IsWeakBlueDomSet G R S := by
  classical
  refine ⟨weakObsGraph k hk, univ.image (obsCycleEdges k hk), ?_,
    weakObsGraph_isFourRegular k hk, weakObsGraph_fourVertexConnected k hk, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [card_image_of_injective _ (obsCycleEdges_injective k hk), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro R hR
    rcases mem_image.mp hR with ⟨f, _, rfl⟩
    exact ⟨obsCycleEdges_isHamilton k hk f, obsCycleEdges_no_weak_dom k hk f⟩

end Sheehan.WeakDomination
