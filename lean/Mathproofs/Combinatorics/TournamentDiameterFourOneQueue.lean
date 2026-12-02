import Mathproofs.Combinatorics.TournamentDiameterFourCenter

/-! Actual construction for the one-queue-floor branch of the fully crossed case. -/

namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (capacity exists_in_degree_of_twice exists_star_of_twice star_queue_pack)
open Sumner.SignedWing (AttachmentWitness WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem forest_root_inj {outgoing : Bool} {pool : Finset V} {n : ℕ}
    {d : Fin n → ℕ} (F : IndexedForest A outgoing pool d) :
    Function.Injective F.root := by
  intro i j eq
  by_contra hn
  have h₁ : F.root i ∈ insert (F.root i) (F.leaves i) := Finset.mem_insert_self _ _
  have h₂ : F.root j ∈ insert (F.root j) (F.leaves j) := Finset.mem_insert_self _ _
  exact Finset.disjoint_left.mp (F.disjoint hn) h₁ (eq.symm ▸ h₂)

private theorem forest_root_avoids {outgoing : Bool} {pool : Finset V} {n : ℕ}
    {d : Fin n → ℕ} (F : IndexedForest A outgoing pool d) (i j : Fin n) :
    F.root i ∉ F.leaves j := by
  intro h
  by_cases he : i = j
  · subst j
    exact F.head_free i h
  · exact Finset.disjoint_left.mp (F.disjoint he)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h)

private theorem forest_leaf_disj {outgoing : Bool} {pool : Finset V} {n : ℕ}
    {d : Fin n → ℕ} (F : IndexedForest A outgoing pool d) :
    Pairwise (fun i j => Disjoint (F.leaves i) (F.leaves j)) := by
  intro i j hn
  refine Finset.disjoint_left.mpr ?_
  intro z hi hj
  exact Finset.disjoint_left.mp (F.disjoint hn)
    (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)

/-- Two disjoint occupied regions suffice; only their roots need have
    the appropriate arcs to the global center. -/
theorem attach_forests_by_occupied_regions (host SP QP : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) (c : V) (hc : c ∈ host)
    (S : IndexedForest A true SP y) (Q : IndexedForest A false QP x)
    (SPs : SP ⊆ host) (QPs : QP ⊆ host)
    (sRoot : ∀ j, A (S.root j) c) (qRoot : ∀ k, A c (Q.root k))
    (notS : c ∉ SP) (notQ : c ∉ QP) (sides : Disjoint SP QP) :
    Nonempty (AttachmentWitness A (CrossArc a b) host (crossIn x) (crossOut y)) := by
  let g : CrossCore a b → V
    | none => c
    | some (.inl i) => S.root i
    | some (.inr i) => Q.root i
  have gi : Function.Injective g := by
    intro u v he
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        cases v with
        | inl j =>
          change c = S.root j at he
          exact (notS (he.symm ▸ S.root_mem j)).elim
        | inr j =>
          change c = Q.root j at he
          exact (notQ (he.symm ▸ Q.root_mem j)).elim
    | some u =>
      cases v with
      | none =>
        cases u with
        | inl j =>
          change S.root j = c at he
          exact (notS (he ▸ S.root_mem j)).elim
        | inr j =>
          change Q.root j = c at he
          exact (notQ (he ▸ Q.root_mem j)).elim
      | some v =>
        cases u with
        | inl j =>
          cases v with
          | inl k =>
            have h := forest_root_inj A S (show S.root j = S.root k from he)
            subst k
            rfl
          | inr k =>
            change S.root j = Q.root k at he
            exact (Finset.disjoint_left.mp sides (S.root_mem j)
              (he.symm ▸ Q.root_mem k)).elim
        | inr j =>
          cases v with
          | inl k =>
            change Q.root j = S.root k at he
            exact (Finset.disjoint_left.mp sides (S.root_mem k)
              (he ▸ Q.root_mem j)).elim
          | inr k =>
            have h := forest_root_inj A Q (show Q.root j = Q.root k from he)
            subst k
            rfl
  let f : CrossCore a b ↪ V := ⟨g,gi⟩
  let I : CrossCore a b → Finset V
    | some (.inr k) => Q.leaves k
    | _ => ∅
  let O : CrossCore a b → Finset V
    | some (.inl j) => S.leaves j
    | _ => ∅
  have fc (k : CrossCore a b) : f k ∈ host := by
    cases k with
    | none => exact hc
    | some k => cases k with
      | inl j => exact SPs (S.root_mem j)
      | inr j => exact QPs (Q.root_mem j)
  have ec (u v : CrossCore a b) (h : CrossArc a b u v) : A (f u) (f v) := by
    cases h with
    | source j => exact sRoot j
    | sink j => exact qRoot j
  have ic (k : CrossCore a b) : (I k).card = crossIn x k := by
    cases k with
    | none => simp [I,crossIn]
    | some k => cases k with
      | inl j => simp [I,crossIn]
      | inr j => exact Q.leaf_count j
  have oc (k : CrossCore a b) : (O k).card = crossOut y k := by
    cases k with
    | none => simp [O,crossOut]
    | some k => cases k with
      | inl j => exact S.leaf_count j
      | inr j => simp [O,crossOut]
  have hi (k : CrossCore a b) (z : V) (hz : z ∈ I k) : z ∈ host ∧ A z (f k) := by
    cases k with
    | none => simp [I] at hz
    | some k => cases k with
      | inl j => simp [I] at hz
      | inr j =>
        exact ⟨QPs (Q.leaves_sub j hz),Q.edges j z hz⟩
  have ho (k : CrossCore a b) (z : V) (hz : z ∈ O k) : z ∈ host ∧ A (f k) z := by
    cases k with
    | none => simp [O] at hz
    | some k => cases k with
      | inl j =>
        exact ⟨SPs (S.leaves_sub j hz),S.edges j z hz⟩
      | inr j => simp [O] at hz
  have iPool (k : CrossCore a b) : I k ⊆ QP := by
    cases k with
    | none => simp [I]
    | some k => cases k with
      | inl j => simp [I]
      | inr j => exact Q.leaves_sub j
  have oPool (k : CrossCore a b) : O k ⊆ SP := by
    cases k with
    | none => simp [O]
    | some k => cases k with
      | inl j => exact S.leaves_sub j
      | inr j => simp [O]
  refine ⟨⟨f,I,O,fc,ec,ic,oc,hi,ho,?_,?_,?_,?_,?_⟩⟩
  · intro j k hn
    cases j with
    | none => simp [I]
    | some j =>
      cases k with
      | none => simp [I]
      | some k =>
        cases j with
        | inl j => simp [I]
        | inr j =>
          cases k with
          | inl k => simp [I]
          | inr k =>
            exact forest_leaf_disj A Q (fun e => hn (e ▸ rfl))
  · intro j k hn
    cases j with
    | none => simp [O]
    | some j =>
      cases k with
      | none => simp [O]
      | some k =>
        cases j with
        | inr j => simp [O]
        | inl j =>
          cases k with
          | inr k => simp [O]
          | inl k =>
            exact forest_leaf_disj A S (fun e => hn (e ▸ rfl))
  · intro j k
    exact Finset.disjoint_left.mpr (fun _ hi ho =>
      Finset.disjoint_left.mp sides (oPool k ho) (iPool j hi))
  · intro j k h
    cases j with
    | none => exact notQ (iPool k h)
    | some j => cases j with
      | inl j => exact Finset.disjoint_left.mp sides (S.root_mem j) (iPool k h)
      | inr j =>
        cases k with
        | none => simp [I] at h
        | some k => cases k with
          | inl k => simp [I] at h
          | inr k => exact forest_root_avoids A Q j k h
  · intro j k h
    cases j with
    | none => exact notS (oPool k h)
    | some j => cases j with
      | inl j =>
        cases k with
        | none => simp [O] at h
        | some k => cases k with
          | inl k => exact forest_root_avoids A S j k h
          | inr k => simp [O] at h
      | inr j => exact Finset.disjoint_left.mp sides (oPool k h) (Q.root_mem j)


/-- The exact occupied set of an indexed forest. -/
def forestOccupied {outgoing : Bool} {pool : Finset V} {n : ℕ} {d : Fin n → ℕ}
    (F : IndexedForest A outgoing pool d) : Finset V :=
  Finset.univ.biUnion (fun i => insert (F.root i) (F.leaves i))

theorem forestOccupied_card {outgoing : Bool} {pool : Finset V} {n : ℕ} {d : Fin n → ℕ}
    (F : IndexedForest A outgoing pool d) :
    (forestOccupied A F).card = (∑ i : Fin n, d i) + n := by
  have dd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => insert (F.root i) (F.leaves i)) := by
    intro i _ j _ h
    exact F.disjoint h
  unfold forestOccupied
  rw [Finset.card_biUnion dd]
  have hcard (i : Fin n) : (insert (F.root i) (F.leaves i)).card = d i+1 := by
    rw [Finset.card_insert_of_notMem (F.head_free i), F.leaf_count i]
  simp only [hcard,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    mul_one,Finset.card_univ,Fintype.card_fin]

private theorem occupied_sub {outgoing : Bool} {pool : Finset V} {n : ℕ} {d : Fin n → ℕ}
    (F : IndexedForest A outgoing pool d) :
    forestOccupied A F ⊆ pool := by
  intro z hz
  obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp hz
  rcases Finset.mem_insert.mp hh with e | h
  · exact e.symm ▸ F.root_mem i
  · exact F.leaves_sub i h

private def narrow_forest {outgoing : Bool} {pool : Finset V} {n : ℕ} {d : Fin n → ℕ}
    (F : IndexedForest A outgoing pool d) :
    IndexedForest A outgoing (forestOccupied A F) d :=
  ⟨F.root,F.leaves,
    (fun i => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_self _ _⟩),
    (fun i z hz => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_of_mem hz⟩),
    F.head_free,F.leaf_count,F.edges,F.disjoint⟩

private theorem degree_loss (P C : Finset V) {z : V}
    (hz : z ∈ C) (hn : z ∉ P) :
    P.card ≤ (P \ C).card + (C.card - 1) := by
  have he : P \ C.erase z = P \ C := by
    ext w
    by_cases h : w = z
    · subst w
      simp [Finset.mem_sdiff,hn]
    · simp [Finset.mem_sdiff,Finset.mem_erase,h]
  have h : P.card ≤ (P \ C.erase z).card + (C.erase z).card :=
    Finset.card_le_card_sdiff_add_card
  rwa [he,Finset.card_erase_of_mem hz] at h

/-- Prioritized leaf pools: give all non-pivot bundles their common
    total first, then the pivot's larger pool has enough remainder. -/
theorem allocate_with_largest_last (b : ℕ) (x : Fin (b+1) → ℕ)
    (pool : Fin (b+1) → Finset V)
    (other : ∀ i : Fin b, (∑ j : Fin b, x j.succ) ≤ (pool i.succ).card)
    (first : (∑ i : Fin (b+1), x i) ≤ (pool 0).card) :
    ∃ leaves : Fin (b+1) → Finset V,
      (∀ i, leaves i ⊆ pool i ∧ (leaves i).card = x i) ∧
      Pairwise (fun i j => Disjoint (leaves i) (leaves j)) := by
  obtain ⟨R,hR,dR⟩ := allocate_uniform_pools Finset.univ
    (fun i : Fin b => x i.succ) (fun i => pool i.succ)
    (fun i _ _ => other i)
  let U := (Finset.univ : Finset (Fin b)).biUnion R
  have hD : ((Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint R :=
    fun i hi j hj ne => dR i hi j hj ne
  have cU : U.card = ∑ j : Fin b, x j.succ := by
    change ((Finset.univ : Finset (Fin b)).biUnion R).card = _
    rw [Finset.card_biUnion hD]
    exact Finset.sum_congr rfl (fun i hi => (hR i hi).2)
  have need : x 0 ≤ (pool 0 \ U).card := by
    have h := first
    rw [Fin.sum_univ_succ] at h
    have hc : (pool 0).card ≤ (pool 0 \ U).card + U.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq need
  have noR (i : Fin b) : Disjoint S (R i) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hr
    exact (Finset.mem_sdiff.mp (hS hz)).2
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hr⟩)
  let P : Fin (b+1) → Finset V := Fin.cases S R
  have p0 : P 0 = S := rfl
  have pS (i : Fin b) : P i.succ = R i := rfl
  refine ⟨P,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [p0]
      exact ⟨(fun _ hz => (Finset.mem_sdiff.mp (hS hz)).1),cS⟩
    · rw [pS]
      exact hR i (Finset.mem_univ _)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        simpa only [p0,pS] using noR j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        simpa only [p0,pS] using (noR i).symm
      · intro h
        simpa only [pS] using dR i (Finset.mem_univ _) j (Finset.mem_univ _)
          (fun e => h (congrArg Fin.succ e))

/-- The largest sink serves as pivot. Choose a predecessor as central
    node with enough successors among the pivot's predecessors. -/
theorem one_queue_choose_sink_core (T : Tournament A) (host : Finset V)
    (t s : ℕ) (hs : 0 < s) (two : 2*s ≤ host.card) (room : 2*t ≤ s) :
    ∃ c ∈ host, ∃ r : Fin (t+1) ↪ V,
      (∀ i, r i ∈ host ∧ A c (r i)) ∧ s ≤ (inPool A host (r 0)).card := by
  classical
  obtain ⟨pivot,hPivot,cPivot⟩ := exists_in_degree_of_twice A T host s hs two
  let S := inPool A host pivot
  have notP : pivot ∉ S := fun h => T.irrefl pivot (Finset.mem_filter.mp h).2
  have hSmall : 2*t ≤ S.card := room.trans cPivot
  have extension : ∃ c ∈ S, ∃ leaves : Finset V, leaves.card = t ∧
      leaves ⊆ S ∧ (∀ z ∈ leaves, A c z) := by
    by_cases ht : 0 < t
    · obtain ⟨C⟩ := exists_star_of_twice A T true S t ht hSmall
      exact ⟨C.center,C.center_in,C.leaves,C.leaf_count,C.leaves_in,C.edges⟩
    · have hz : t = 0 := by omega
      have hpos : 0 < S.card := hs.trans_le cPivot
      obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
      exact ⟨c,hc,∅,by simp [hz],by simp,by simp⟩
  obtain ⟨c,hc,L,cL,hLS,edges⟩ := extension
  let e := (Finset.equivFinOfCardEq cL).symm
  let r : Fin (t+1) → V := Fin.cases pivot (fun i => (e i).val)
  have r0 : r 0 = pivot := rfl
  have rS (i : Fin t) : r i.succ = (e i).val := rfl
  have ri : Function.Injective r := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro h
        rw [r0,rS] at h
        exact (notP (h.symm ▸ hLS (e j).property)).elim
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        rw [r0,rS] at h
        exact (notP (h ▸ hLS (e i).property)).elim
      · intro h
        rw [rS,rS] at h
        exact congrArg Fin.succ (e.injective (Subtype.ext h))
  refine ⟨c,(Finset.mem_filter.mp hc).1,⟨r,ri⟩,?_,cPivot⟩
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ⟨hPivot,(Finset.mem_filter.mp hc).2⟩
  · exact ⟨(Finset.mem_filter.mp (hLS (e i).property)).1,edges _ (e i).property⟩

/-- Finish the one-queue-floor branch from actual host scores. A source
    queue fits at every vertex, while no vertex reaches the sink queue
    outdegree (as follows from global avoidance and the center lemma).
    The sinks' largest bundle is the designated index zero. -/
theorem one_queue_host_embedding (T : Tournament A) (host : Finset V)
    (a b X Y v : ℕ) (x : Fin (b+1) → ℕ) (y : Fin a → ℕ)
    (xp : ∀ i, 0 < x i) (yp : ∀ j, 0 < y j)
    (xSum : (∑ i : Fin (b+1), x i) = X) (ySum : (∑ j : Fin a, y j) = Y)
    (xCount : b+1 ≤ X) (yCount : a ≤ Y)
    (size : host.card = hostOrder X Y a (b+1))
    (capUpper : v ≤ X) (largest : v ≤ x 0 + (b+1) - 1)
    (sourceFloor : ∀ z ∈ host, capacity (List.ofFn y) ≤ (inPool A host z).card)
    (sinkAvoid : ∀ z ∈ host, (outPool A host z).card < X+v) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ j k, WingArc (CrossArc a (b+1)) (crossIn x) (crossOut y) j k →
        A (f j).val (f k).val := by
  classical
  let q := a + (b+1)
  let halfN := half X Y a (b+1)
  have hn : halfN = X+Y+q := rfl
  have hM : host.card = 2*halfN := size
  have hPos : 0 < halfN := by omega
  have hroom : 2*b ≤ halfN := by omega
  obtain ⟨c,hc,g,hg,hPivot⟩ := one_queue_choose_sink_core A T host b halfN
    hPos (by omega) hroom
  have sf := star_queue_pack A T true (inPool A host c) (List.ofFn y)
    (by intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact yp i) (sourceFloor c hc)
  obtain ⟨S⟩ := indexed_forest_of_packed A true _ a y sf
  let U := forestOccupied A S
  have hU : U ⊆ inPool A host c := occupied_sub A S
  have cU : U.card = Y+a := by simpa only [ySum] using forestOccupied_card A S
  have noU : c ∉ U := fun hm => T.irrefl c (Finset.mem_filter.mp (hU hm)).2
  have noG (i : Fin (b+1)) : g i ∉ U := by
    intro hi
    exact T.asymm (hg i).2 (Finset.mem_filter.mp (hU hi)).2
  have gne (i : Fin (b+1)) : g i ≠ c := fun hi => T.irrefl c (hi ▸ (hg i).2)
  let G : Finset V := (Finset.univ : Finset (Fin (b+1))).map g
  have cG : G.card = b+1 := by simp [G]
  have gG (i : Fin (b+1)) : g i ∈ G :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let used := insert c (U ∪ G)
  have usedBound : used.card ≤ Y+q+1 := by
    have hu := Finset.card_union_le U G
    have hc' := Finset.card_insert_le c (U ∪ G)
    change used.card ≤ (U ∪ G).card + 1 at hc'
    omega
  have rootUsed (i : Fin (b+1)) : g i ∈ used :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (gG i)))
  let pool (i : Fin (b+1)) := inPool A host (g i) \ used
  have loss (i : Fin (b+1)) : (inPool A host (g i)).card ≤ (pool i).card + Y+q := by
    have self : g i ∉ inPool A host (g i) := fun hs =>
      T.irrefl (g i) (Finset.mem_filter.mp hs).2
    have h := degree_loss (inPool A host (g i)) used (rootUsed i) self
    change (inPool A host (g i)).card ≤ (pool i).card + (used.card-1) at h
    omega
  have dFloor (i : Fin (b+1)) : host.card ≤ (inPool A host (g i)).card + (X+v) := by
    have h := Sumner.StarForest.pool_degree_partition A T host (hg i).1
    have hout := sinkAvoid (g i) (hg i).1
    omega
  have xRest : (∑ j : Fin b, x j.succ) = X-x 0 := by
    have ht := xSum
    rw [Fin.sum_univ_succ] at ht
    omega
  have anyRoom (i : Fin b) : (∑ j : Fin b, x j.succ) ≤ (pool i.succ).card := by
    have hD := dFloor i.succ
    have hLoss := loss i.succ
    have hBudget := (one_queue_cleanup X Y a (b+1) v (x 0)
      (by omega) yCount xCount capUpper largest).2.1
    rw [xRest]
    rw [← size] at hBudget
    change X+v+Y+q+(X-x 0) ≤ host.card at hBudget
    omega
  have firstRoom : (∑ i : Fin (b+1), x i) ≤ (pool 0).card := by
    have hLoss := loss 0
    rw [xSum]
    omega
  obtain ⟨leaves,hl,hDis⟩ := allocate_with_largest_last b x pool anyRoom firstRoom
  let VQ := host \ insert c U
  have leafInfo (i : Fin (b+1)) (z : V) (hz : z ∈ leaves i) :
      z ∈ host ∧ A z (g i) ∧ z ∉ used := by
    have h := Finset.mem_sdiff.mp ((hl i).1 hz)
    exact ⟨(Finset.mem_filter.mp h.1).1,(Finset.mem_filter.mp h.1).2,h.2⟩
  have qRoot (i : Fin (b+1)) : g i ∈ VQ := by
    refine Finset.mem_sdiff.mpr ⟨(hg i).1,?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with h | h
    · exact gne i h
    · exact noG i h
  have qLeaves (i : Fin (b+1)) : leaves i ⊆ VQ := by
    intro z hz
    have hf := leafInfo i z hz
    refine Finset.mem_sdiff.mpr ⟨hf.1,?_⟩
    intro hh
    apply hf.2.2
    rcases Finset.mem_insert.mp hh with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl h))
  have qSkip (i j : Fin (b+1)) : g i ∉ leaves j := fun hh =>
    (leafInfo j _ hh).2.2 (rootUsed i)
  have qDis : Pairwise (fun i j => Disjoint (insert (g i) (leaves i))
      (insert (g j) (leaves j))) := by
    intro i j hn'
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
      rcases Finset.mem_insert.mp h₂ with h₂ | h₂
    · exact hn' (g.injective (h₁.symm.trans h₂))
    · exact qSkip i j (h₁ ▸ h₂)
    · exact qSkip j i (h₂ ▸ h₁)
    · exact Finset.disjoint_left.mp (hDis hn') h₁ h₂
  let Q : IndexedForest A false VQ x :=
    ⟨g,leaves,qRoot,qLeaves,(fun i => qSkip i i),(fun i => (hl i).2),
      (fun i z hz => (leafInfo i z hz).2.1),qDis⟩
  have uHost : U ⊆ host := fun z hz => (Finset.mem_filter.mp (hU hz)).1
  have qHost : VQ ⊆ host := fun z hz => (Finset.mem_sdiff.mp hz).1
  have nQ : c ∉ VQ := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have dUQ : Disjoint U VQ := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hz)
  obtain ⟨W⟩ := attach_forests_by_occupied_regions A host U VQ x y c hc
    (narrow_forest A S) Q uHost qHost
    (fun j => (Finset.mem_filter.mp (S.root_mem j)).2)
    (fun i => (hg i).2) noU nQ dUQ
  exact W.toEmbedding

#print axioms Sumner.DiameterFour.attach_forests_by_occupied_regions
#print axioms Sumner.DiameterFour.forestOccupied_card
#print axioms Sumner.DiameterFour.allocate_with_largest_last
#print axioms Sumner.DiameterFour.one_queue_choose_sink_core
#print axioms Sumner.DiameterFour.one_queue_host_embedding

end Sumner.DiameterFour
