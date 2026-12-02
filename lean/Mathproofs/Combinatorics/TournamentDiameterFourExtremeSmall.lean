import Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge

/-! Extreme fully crossed case with a small global indegree floor. -/

namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (capacity star_queue_pack exists_star_of_twice)
open Sumner.SignedWing (WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]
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

private def mk_forest {n : ℕ} (side : Bool) (C : Finset V) (d : Fin n → ℕ)
    (r : Fin n ↪ V) (l : Fin n → Finset V) (hr : ∀ i, r i ∈ C)
    (hl : ∀ i, l i ⊆ C) (hs : ∀ i j, r i ∉ l j)
    (hc : ∀ i, (l i).card = d i)
    (he : ∀ i z, z ∈ l i → if side then A (r i) z else A z (r i))
    (hd : Pairwise (fun i j => Disjoint (l i) (l j))) :
    IndexedForest A side C d := by
  refine ⟨r,l,hr,hl,fun i => hs i i,hc,he,?_⟩
  intro i j hij
  refine Finset.disjoint_left.mpr ?_
  intro z hz hw
  rcases Finset.mem_insert.mp hz with hz | hz <;>
    rcases Finset.mem_insert.mp hw with hw | hw
  · exact hij (r.injective (hz.symm.trans hw))
  · exact hs i j (hz ▸ hw)
  · exact hs j i (hw ▸ hz)
  · exact Finset.disjoint_left.mp (hd hij) hz hw

/-- On the small-floor branch the complete sink forest is already
    packed. Allocate only source leaves, and use its actual occupied set. -/
theorem finish_small_floor_sources (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) (c : V) (hc : c ∈ host)
    (sr : Fin (a+1) ↪ V) (hs : ∀ i, sr i ∈ inPool A host c)
    (Q : IndexedForest A false (outPool A host c) x)
    (X Y : ℕ) (xSum : (∑ j : Fin b, x j) = X)
    (ySum : (∑ i : Fin (a+1), y i) = Y)
    (otherFloor : ∀ i : Fin a,
      X+(a+1+b)+(Y-y 0) ≤ (outPool A host (sr i.succ)).card)
    (pivotFloor : X+(a+1+b)+Y ≤ (outPool A host (sr 0)).card) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc (a+1) b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  classical
  let U := forestOccupied A Q
  have rootU (j : Fin b) : Q.root j ∈ U :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
  have leafU (j : Fin b) : Q.leaves j ⊆ U := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_insert_of_mem hz⟩
  have uOut : U ⊆ outPool A host c := by
    intro z hz
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_insert.mp hj with he | hl
    · exact he.symm ▸ Q.root_mem j
    · exact Q.leaves_sub j hl
  have sizeU : U.card = X+b := by
    have he := forestOccupied_card A Q
    simpa only [U,xSum] using he
  have uc : c ∉ U := fun h => T.irrefl c (Finset.mem_filter.mp (uOut h)).2
  have rootsNotU (i : Fin (a+1)) : sr i ∉ U := fun h =>
    T.asymm (Finset.mem_filter.mp (hs i)).2 (Finset.mem_filter.mp (uOut h)).2
  have rootsNotC (i : Fin (a+1)) : sr i ≠ c := fun h =>
    T.irrefl c (h ▸ (Finset.mem_filter.mp (hs i)).2)
  let R := (Finset.univ : Finset (Fin (a+1))).map sr
  have rcard : R.card = a+1 := by simp [R]
  have inR (i : Fin (a+1)) : sr i ∈ R :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let used := insert c (U ∪ R)
  have usedCap : used.card ≤ X+(a+1+b)+1 := by
    have h := Finset.card_union_le U R
    have h' := Finset.card_insert_le c (U ∪ R)
    change used.card ≤ (U ∪ R).card+1 at h'
    omega
  have iu (i : Fin (a+1)) : sr i ∈ used :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (inR i)))
  let P (i : Fin (a+1)) := outPool A host (sr i) \ used
  have loss (i : Fin (a+1)) :
      (outPool A host (sr i)).card ≤ (P i).card + (used.card-1) :=
    degree_loss (outPool A host (sr i)) used (iu i)
      (fun h => T.irrefl (sr i) (Finset.mem_filter.mp h).2)
  have tailSum : (∑ i : Fin a, y i.succ) = Y-y 0 := by
    have he := ySum
    rw [Fin.sum_univ_succ] at he
    omega
  have tailRoom (i : Fin a) : (∑ j : Fin a, y j.succ) ≤ (P i.succ).card := by
    rw [tailSum]
    have h := loss i.succ
    have h' := otherFloor i
    omega
  have pivotRoom : (∑ j : Fin (a+1), y j) ≤ (P 0).card := by
    rw [ySum]
    have h := loss 0
    omega
  obtain ⟨LO,lor,odis⟩ := allocate_with_largest_last a y P tailRoom pivotRoom
  let SP := host \ insert c U
  have spHost : SP ⊆ host := fun _ h => (Finset.mem_sdiff.mp h).1
  have spRoot (i : Fin (a+1)) : sr i ∈ SP := by
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hs i)).1,?_⟩
    intro h
    exact (Finset.mem_insert.mp h).elim (rootsNotC i) (rootsNotU i)
  have outInfo (i : Fin (a+1)) (z : V) (hz : z ∈ LO i) :
      z ∈ host ∧ A (sr i) z ∧ z ∉ used := by
    have h := Finset.mem_sdiff.mp ((lor i).1 hz)
    exact ⟨(Finset.mem_filter.mp h.1).1,(Finset.mem_filter.mp h.1).2,h.2⟩
  have spLeaf (i : Fin (a+1)) : LO i ⊆ SP := by
    intro z hz
    have h := outInfo i z hz
    refine Finset.mem_sdiff.mpr ⟨h.1,?_⟩
    intro hn
    rcases Finset.mem_insert.mp hn with he | hu
    · exact h.2.2 (he.symm ▸ Finset.mem_insert_self _ _)
    · exact h.2.2 (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hu)))
  let SF := mk_forest A true SP y sr LO spRoot spLeaf
    (fun i j hz => (outInfo j _ hz).2.2 (iu i)) (fun i => (lor i).2)
    (fun i z hz => (outInfo i z hz).2.1) odis
  let QF : IndexedForest A false U x :=
    ⟨Q.root,Q.leaves,rootU,leafU,Q.head_free,Q.leaf_count,Q.edges,Q.disjoint⟩
  have sides : Disjoint SP U := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hu
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem hu)
  obtain ⟨W⟩ := attach_forests_by_occupied_regions A host SP U x y c hc SF QF
    spHost (fun _ hz => (Finset.mem_filter.mp (uOut hz)).1)
    (fun i => (Finset.mem_filter.mp (hs i)).2)
    (fun j => (Finset.mem_filter.mp (Q.root_mem j)).2)
    (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)) uc sides
  exact W.toEmbedding

/-- Choose a center in H ∩ N⁺(s) and all the distinct source roots. -/
theorem extreme_small_core_seats (T : Tournament A) (host H : Finset V)
    (a : ℕ) (ha : 0 < a) (s : V) (hs : s ∈ host) (Hhost : H ⊆ host)
    (many : 2*a < (H ∩ outPool A host s).card) :
    ∃ c ∈ H, ∃ sr : Fin (a+1) ↪ V, sr 0 = s ∧
      (∀ i, sr i ∈ inPool A host c) ∧ (∀ i : Fin a, sr i.succ ∈ H) := by
  classical
  let S := outPool A host s
  let H' := H.erase s
  let I := H ∩ S
  have sNot : s ∉ S := fun h => T.irrefl s (Finset.mem_filter.mp h).2
  let bad := I.filter (fun c => (inPool A H' c).card < a)
  have sub : bad ⊆ H' := by
    intro c hc
    have h := Finset.mem_inter.mp (Finset.mem_filter.mp hc).1
    refine Finset.mem_erase.mpr ⟨?_,h.1⟩
    intro he
    exact sNot (he ▸ h.2)
  have cap : bad.card ≤ 2*a-1 :=
    card_low_indegree_subset A T H' bad a ha sub
      (fun _ h => (Finset.mem_filter.mp h).2)
  have strict : bad.card < I.card := by
    change 2*a < I.card at many
    omega
  obtain ⟨c,hc,hcGood⟩ := Finset.exists_mem_notMem_of_card_lt_card strict
  have hci := Finset.mem_inter.mp hc
  have need : a ≤ (inPool A H' c).card := by
    by_contra h
    have h' : (inPool A H' c).card < a := by omega
    exact hcGood (Finset.mem_filter.mpr ⟨hc,h'⟩)
  obtain ⟨P,hP,cP⟩ := Finset.exists_subset_card_eq need
  let eP := (Finset.equivFinOfCardEq cP).symm
  let f : Fin (a+1) → V := Fin.cases s (fun i => (eP i).val)
  have f0 : f 0 = s := rfl
  have fS (i : Fin a) : f i.succ = (eP i).val := rfl
  have fromP (i : Fin a) : (eP i).val ∈ H' ∧ A (eP i).val c :=
    Finset.mem_filter.mp (hP (eP i).property)
  have eI : Function.Injective f := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro h
        rw [f0,fS] at h
        exact ((Finset.mem_erase.mp (fromP j).1).1 h.symm).elim
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        rw [f0,fS] at h
        exact ((Finset.mem_erase.mp (fromP i).1).1 h).elim
      · intro h
        simp only [fS] at h
        exact congrArg Fin.succ (eP.injective (Subtype.ext h))
  refine ⟨c,hci.1,⟨f,eI⟩,rfl,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp hci.2).2⟩
    · exact Finset.mem_filter.mpr ⟨Hhost (Finset.mem_erase.mp (fromP i).1).2,(fromP i).2⟩
  · intro i
    exact (Finset.mem_erase.mp (fromP i).1).2

/-- Integration of the small-floor branch from the derived strong
    source mass inequality. No additional tournament promise is used. -/
theorem extreme_small_host_embedding (T : Tournament A) (host H : Finset V)
    (a b X Y u v : ℕ) (x : Fin b → ℕ) (y : Fin (a+1) → ℕ)
    (ha : 0 < a)
    (xSum : (∑ j : Fin b, x j) = X) (ySum : (∑ i : Fin (a+1), y i) = Y)
    (size : host.card = hostOrder X Y (a+1) b) (Hhost : H ⊆ host)
    (hv : v ≤ X) (hu : u ≤ Y) (largest : u ≤ y 0 + (a+1)-1)
    (lowerH : 2*Y+2*arms (a+1) b+1 ≤ H.card+2*v)
    (highOut : ∀ z ∈ H, 2*X+Y+2*arms (a+1) b ≤ (outPool A host z).card+u)
    (strongY : 3*X+(a+1) < Y+b+3) (xp : ∀ i, 0 < x i)
    (sinkCapacity : capacity (List.ofFn x) = X+v) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc (a+1) b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  let n1 := half X Y (a+1) b
  have hEq : n1 = X+Y+(a+1+b) := rfl
  have nPos : 0 < n1 := by omega
  have nRoom : 2*n1 ≤ host.card := by rw [size] <;> exact le_rfl
  obtain ⟨W⟩ := exists_star_of_twice A T true host n1 nPos nRoom
  let s := W.center
  have hs : s ∈ host := W.center_in
  have hPool : W.leaves ⊆ outPool A host s := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨W.leaves_in hz,W.edges z hz⟩
  have hn1 : n1 ≤ (outPool A host s).card := by
    have h := Finset.card_le_card hPool
    rwa [W.leaf_count] at h
  let S := outPool A host s
  have sub : H ∪ S ⊆ host := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => Hhost h)
      (fun h => (Finset.mem_filter.mp h).1)
  have pigeon : H.card+S.card ≤ hostOrder X Y (a+1) b+(H ∩ S).card := by
    have h := Finset.card_le_card sub
    have he := Finset.card_union_add_card_inter H S
    omega
  have large := extreme_intersection X Y (a+1) b v H.card S.card (H ∩ S).card
    (by omega) hv strongY lowerH hn1 pigeon
  have many : 2*a < (H ∩ outPool A host s).card := by
    change 2*a < (H ∩ S).card
    omega
  obtain ⟨c,hc,sr,hp,hr,hh⟩ := extreme_small_core_seats A T host H a ha s hs Hhost many
  have e := extreme_cleanup X Y (a+1) b u v (y 0) hv hu largest
  have capacityFit : capacity (List.ofFn x) ≤ (outPool A host c).card := by
    rw [sinkCapacity]
    have h := highOut c hc
    exact Nat.le_of_add_le_add_right (e.1.trans h)
  have packed := star_queue_pack A T false (outPool A host c) (List.ofFn x)
    (by intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact xp i) capacityFit
  obtain ⟨Q⟩ := indexed_forest_of_packed A false _ b x packed
  have others : ∀ i : Fin a, X+(a+1+b)+(Y-y 0) ≤ (outPool A host (sr i.succ)).card := by
    intro i
    have h := highOut _ (hh i)
    have h' := e.2.1
    simp only [arms] at h h'
    omega
  have pivot : X+(a+1+b)+Y ≤ (outPool A host (sr 0)).card := by rw [hp]; omega
  exact finish_small_floor_sources A T host x y c (Hhost hc) sr hr Q X Y xSum ySum others pivot

#print axioms Sumner.DiameterFour.finish_small_floor_sources
#print axioms Sumner.DiameterFour.extreme_small_core_seats
#print axioms Sumner.DiameterFour.extreme_small_host_embedding

end Sumner.DiameterFour
