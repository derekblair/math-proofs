import Mathproofs.Combinatorics.TournamentDiameterFourOneQueue

/-! Extreme fully crossed case with a large global indegree floor. -/

namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (card_le_twice_add_one exists_star_of_twice)
open Sumner.SignedWing (WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Low-degree vertices in a designated induced pool, even after
    restricting to a subset of that pool. -/
theorem card_low_indegree_subset (T : Tournament A) (pool bad : Finset V) (d : ℕ)
    (positive : 0 < d) (sub : bad ⊆ pool)
    (low : ∀ z ∈ bad, (inPool A pool z).card < d) :
    bad.card ≤ 2*d-1 := by
  have q := card_le_twice_add_one A T bad (d-1) (by
    intro z hz
    have mon : (inPool A bad z).card ≤ (inPool A pool z).card := by
      apply Finset.card_le_card
      intro w hw
      exact Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
    have hl := low z hz
    omega)
  omega

theorem card_low_outdegree_subset (T : Tournament A) (pool bad : Finset V) (d : ℕ)
    (positive : 0 < d) (sub : bad ⊆ pool)
    (low : ∀ z ∈ bad, (outPool A pool z).card < d) :
    bad.card ≤ 2*d-1 := by
  let B : V → V → Prop := fun x y => A y x
  letI : DecidableRel B := fun x y => ‹DecidableRel A› y x
  have TB : Tournament B := ⟨T.irrefl,fun h => T.asymm h,fun h => (T.complete h).symm⟩
  exact card_low_indegree_subset B TB pool bad d positive sub low

/-- Find an actual center and all roots in the large-floor subcase.
    The pivot s is the zeroth source. a is the number of other sources. -/
theorem extreme_large_core_seats (T : Tournament A) (host L H : Finset V)
    (a b PX : ℕ) (ha : 0 < a) (hb : 0 < b)
    (s : V) (hs : s ∈ H)
    (Lhost : L ⊆ host) (Hhost : H ⊆ host) (cover : L ∪ H = host)
    (lowCap : ∀ z ∈ L, (outPool A host z).card < PX)
    (crossQuota : PX+(a+1)-1 ≤ H.card)
    (enough : 2*((a+1)+b) ≤ (outPool A host s).card) :
    ∃ c ∈ host, ∃ sr : Fin (a+1) ↪ V, ∃ qr : Fin b ↪ V,
      sr 0 = s ∧ (∀ i, sr i ∈ H ∧ A (sr i) c) ∧
      (∀ j, qr j ∈ host ∧ A c (qr j)) := by
  classical
  let S := outPool A host s
  let H' := H.erase s
  have Ssub : S ⊆ host := fun _ hz => (Finset.mem_filter.mp hz).1
  have sNot : s ∉ S := fun h => T.irrefl s (Finset.mem_filter.mp h).2
  have outside (c : V) (hc : c ∈ S) (hn : c ∉ H') :
      a ≤ (inPool A H' c).card := by
    have hcs : c ≠ s := fun he => sNot (he ▸ hc)
    have hcH : c ∉ H := fun h => hn (Finset.mem_erase.mpr ⟨hcs,h⟩)
    have hm : c ∈ L ∪ H := by rw [cover]; exact Ssub hc
    have hl : c ∈ L := (Finset.mem_union.mp hm).resolve_right hcH
    have needed := cross_in_quota A T host H (a+1) Hhost hcH (by
      have h := lowCap c hl
      omega)
    let P := inPool A H c
    have sub : P.erase s ⊆ inPool A H' c := by
      intro z hz
      have hh := Finset.mem_erase.mp hz
      have hf := Finset.mem_filter.mp hh.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hh.1,hf.1⟩,hf.2⟩
    have hcard := Finset.card_le_card sub
    change a+1 ≤ P.card at needed
    by_cases h : s ∈ P
    · rw [Finset.card_erase_of_mem h] at hcard
      omega
    · rw [Finset.erase_eq_of_notMem h] at hcard
      omega
  let BI := (S ∩ H').filter (fun c => (inPool A H' c).card < a)
  let BO := S.filter (fun c => (outPool A S c).card < b)
  have capI : BI.card ≤ 2*a-1 :=
    card_low_indegree_subset A T H' BI a ha
      (fun _ hz => (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).2)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
  have capO : BO.card ≤ 2*b-1 :=
    card_low_outdegree_subset A T S BO b hb
      (fun _ hz => (Finset.mem_filter.mp hz).1) (fun _ hz => (Finset.mem_filter.mp hz).2)
  have badSmall : (BI ∪ BO).card < S.card := by
    have h := Finset.card_union_le BI BO
    change 2*((a+1)+b) ≤ S.card at enough
    omega
  obtain ⟨c,hc,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card badSmall
  have needI : a ≤ (inPool A H' c).card := by
    by_cases hcH : c ∈ H'
    · by_contra h
      have hh : (inPool A H' c).card < a := by omega
      exact hn (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hc,hcH⟩,hh⟩)))
    · exact outside c hc hcH
  have needO : b ≤ (outPool A S c).card := by
    by_contra h
    have hh : (outPool A S c).card < b := by omega
    exact hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc,hh⟩)))
  obtain ⟨P,hP,cP⟩ := Finset.exists_subset_card_eq needI
  obtain ⟨Q,hQ,cQ⟩ := Finset.exists_subset_card_eq needO
  let eP := (Finset.equivFinOfCardEq cP).symm
  let eQ := (Finset.equivFinOfCardEq cQ).symm
  let f : Fin (a+1) → V := Fin.cases s (fun i => (eP i).val)
  have f0 : f 0 = s := rfl
  have fS (i : Fin a) : f i.succ = (eP i).val := rfl
  have fromP (i : Fin a) : (eP i).val ∈ H' ∧ A (eP i).val c :=
    Finset.mem_filter.mp (hP (eP i).property)
  have fromQ (i : Fin b) : (eQ i).val ∈ S ∧ A c (eQ i).val :=
    Finset.mem_filter.mp (hQ (eQ i).property)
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
  let g : Fin b ↪ V := ⟨fun i => (eQ i).val, by
    intro i j h
    exact eQ.injective (Subtype.ext h)⟩
  refine ⟨c,Ssub hc,⟨f,eI⟩,g,rfl,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨hs,(Finset.mem_filter.mp hc).2⟩
    · exact ⟨(Finset.mem_erase.mp (fromP i).1).2,(fromP i).2⟩
  · intro j
    exact ⟨Ssub (fromQ j).1,(fromQ j).2⟩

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

/-- A reusable placement completion: first all sink leaves, then the
    nonpivot source leaves, then the zeroth source's leaves. Pool floors
    are stated as full-host scores with exact used-seat allowances. -/
theorem fill_crossed_large_floor (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin (a+1) → ℕ) (c : V) (hc : c ∈ host)
    (sr : Fin (a+1) ↪ V) (qr : Fin b ↪ V)
    (hs : ∀ i, sr i ∈ host ∧ A (sr i) c)
    (hq : ∀ j, qr j ∈ host ∧ A c (qr j))
    (X Y : ℕ) (xSum : (∑ j : Fin b, x j) = X)
    (ySum : (∑ i : Fin (a+1), y i) = Y)
    (sinkFloor : ∀ j, X+(a+1+b) ≤ (inPool A host (qr j)).card)
    (otherFloor : ∀ i : Fin a,
      X+(a+1+b)+(Y-y 0) ≤ (outPool A host (sr i.succ)).card)
    (pivotFloor : X+(a+1+b)+Y ≤ (outPool A host (sr 0)).card) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc (a+1) b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  classical
  let q := a+1+b
  let S := (Finset.univ : Finset (Fin (a+1))).map sr
  let Q := (Finset.univ : Finset (Fin b)).map qr
  have cS : S.card = a+1 := by simp [S]
  have cQ : Q.card = b := by simp [Q]
  have sm (i : Fin (a+1)) : sr i ∈ S := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have qm (i : Fin b) : qr i ∈ Q := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let C := insert c (S ∪ Q)
  have cC : C.card ≤ q+1 := by
    have h := Finset.card_union_le S Q
    have h' := Finset.card_insert_le c (S ∪ Q)
    change C.card ≤ (S ∪ Q).card+1 at h'
    dsimp [q]
    omega
  have sC (i : Fin (a+1)) : sr i ∈ C :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (sm i)))
  have qC (i : Fin b) : qr i ∈ C :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (qm i)))
  have cCore : c ∈ C := Finset.mem_insert_self _ _
  have nS (i : Fin (a+1)) : c ≠ sr i := by
    intro h
    exact T.irrefl c (h.symm ▸ (hs i).2)
  have nQ (i : Fin b) : c ≠ qr i := by
    intro h
    exact T.irrefl c (h.symm ▸ (hq i).2)
  have nsq (i : Fin (a+1)) (j : Fin b) : sr i ≠ qr j := by
    intro h
    exact T.asymm (h ▸ (hs i).2) (hq j).2
  let IP (j : Fin b) := inPool A host (qr j) \ C
  have iRoom : ∀ j ∈ (Finset.univ : Finset (Fin b)), 0 < x j →
      (∑ i : Fin b, x i) ≤ (IP j).card := by
    intro j _ _
    rw [xSum]
    have self : qr j ∉ inPool A host (qr j) := fun hm =>
      T.irrefl (qr j) (Finset.mem_filter.mp hm).2
    have hd := degree_loss (inPool A host (qr j)) C (qC j) self
    have ns := sinkFloor j
    change (inPool A host (qr j)).card ≤ (IP j).card + (C.card-1) at hd
    dsimp [q] at cC
    omega
  obtain ⟨LI,li,dLI⟩ := allocate_uniform_pools Finset.univ x IP iRoom
  have lir (j : Fin b) : LI j ⊆ IP j ∧ (LI j).card = x j := li j (Finset.mem_univ _)
  have ldis : Pairwise (fun i j => Disjoint (LI i) (LI j)) :=
    fun {i j} h => dLI i (Finset.mem_univ _) j (Finset.mem_univ _) h
  let U := (Finset.univ : Finset (Fin b)).biUnion LI
  have cU : U.card = X := by
    have pd : ((Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint LI :=
      fun _ _ _ _ hh => ldis hh
    change ((Finset.univ : Finset (Fin b)).biUnion LI).card = X
    rw [Finset.card_biUnion pd,← xSum]
    exact Finset.sum_congr rfl (fun j h => (li j h).2)
  have uI (j : Fin b) : LI j ⊆ U := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩
  let used := C ∪ U
  have usedCap : used.card ≤ X+q+1 := by
    have h := Finset.card_union_le C U
    change used.card ≤ C.card + U.card at h
    omega
  let OP (i : Fin (a+1)) := outPool A host (sr i) \ used
  have oLoss (i : Fin (a+1)) : (outPool A host (sr i)).card ≤ (OP i).card + X+q := by
    have self : sr i ∉ outPool A host (sr i) := fun hm =>
      T.irrefl (sr i) (Finset.mem_filter.mp hm).2
    have h := degree_loss (outPool A host (sr i)) used
      (Finset.mem_union.mpr (Or.inl (sC i))) self
    change (outPool A host (sr i)).card ≤ (OP i).card + (used.card-1) at h
    omega
  have tailSum : (∑ i : Fin a, y i.succ) = Y-y 0 := by
    have h := ySum
    rw [Fin.sum_univ_succ] at h
    omega
  have oRoom (i : Fin a) : (∑ j : Fin a, y j.succ) ≤ (OP i.succ).card := by
    rw [tailSum]
    have h := oLoss i.succ
    have hh := otherFloor i
    dsimp [q] at h
    omega
  have oFirst : (∑ i : Fin (a+1), y i) ≤ (OP 0).card := by
    rw [ySum]
    have h := oLoss 0
    dsimp [q] at h
    omega
  obtain ⟨LO,lor,odis⟩ := allocate_with_largest_last a y OP oRoom oFirst
  have inInfo (j : Fin b) (z : V) (hz : z ∈ LI j) :
      z ∈ host ∧ A z (qr j) ∧ z ∉ C := by
    have h := Finset.mem_sdiff.mp ((lir j).1 hz)
    exact ⟨(Finset.mem_filter.mp h.1).1,(Finset.mem_filter.mp h.1).2,h.2⟩
  have outInfo (i : Fin (a+1)) (z : V) (hz : z ∈ LO i) :
      z ∈ host ∧ A (sr i) z ∧ z ∉ used := by
    have h := Finset.mem_sdiff.mp ((lor i).1 hz)
    exact ⟨(Finset.mem_filter.mp h.1).1,(Finset.mem_filter.mp h.1).2,h.2⟩
  let VP := (Finset.univ : Finset (Fin (a+1))).biUnion
    (fun i => insert (sr i) (LO i))
  let VQ := host \ insert c VP
  have sVP (i : Fin (a+1)) : sr i ∈ VP :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
  have oVP (i : Fin (a+1)) : LO i ⊆ VP := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_of_mem hz⟩
  have VPHost : VP ⊆ host := by
    intro z hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_insert.mp h with h | h
    · exact h.symm ▸ (hs i).1
    · exact (outInfo i z h).1
  have noCenterP : c ∉ VP := by
    intro hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_insert.mp h with h | h
    · exact nS i h
    · exact (outInfo i c h).2.2 (Finset.mem_union.mpr (Or.inl cCore))
  have qVQ (j : Fin b) : qr j ∈ VQ := by
    refine Finset.mem_sdiff.mpr ⟨(hq j).1,?_⟩
    intro hz
    rcases Finset.mem_insert.mp hz with hn | hp
    · exact nQ j hn.symm
    · obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp hp
      rcases Finset.mem_insert.mp hh with he | hw
      · exact nsq i j he.symm
      · exact (outInfo i _ hw).2.2 (Finset.mem_union.mpr (Or.inl (qC j)))
  have iVQ (j : Fin b) : LI j ⊆ VQ := by
    intro z hz
    have hi := inInfo j z hz
    refine Finset.mem_sdiff.mpr ⟨hi.1,?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with e | hp
    · exact hi.2.2 (e.symm ▸ cCore)
    · obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hp
      rcases Finset.mem_insert.mp h with he | hw
      · exact hi.2.2 (he.symm ▸ sC i)
      · exact (outInfo i z hw).2.2 (Finset.mem_union.mpr (Or.inr (uI j hz)))
  let Sf := mk_forest A true VP y sr LO sVP oVP
    (fun i j hz => (outInfo j _ hz).2.2 (Finset.mem_union.mpr (Or.inl (sC i))))
    (fun i => (lor i).2) (fun i z hz => (outInfo i z hz).2.1) odis
  let Qf := mk_forest A false VQ x qr LI qVQ iVQ
    (fun i j hz => (inInfo j _ hz).2.2 (qC i))
    (fun j => (lir j).2) (fun j z hz => (inInfo j z hz).2.1) ldis
  have VQHost : VQ ⊆ host := fun _ h => (Finset.mem_sdiff.mp h).1
  have noCenterQ : c ∉ VQ := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have disj : Disjoint VP VQ := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hz)
  obtain ⟨W⟩ := attach_forests_by_occupied_regions A host VP VQ x y c hc
    Sf Qf VPHost VQHost (fun j => (hs j).2) (fun j => (hq j).2) noCenterP noCenterQ disj
  exact W.toEmbedding

/-- Integration of the large-floor extreme branch from the previously
    derived score partition and mass bound. Every selected vertex and
    leaf is in the actual host. -/
theorem extreme_large_host_embedding (T : Tournament A) (host L H : Finset V)
    (a b X Y u v : ℕ) (x : Fin b → ℕ) (y : Fin (a+1) → ℕ)
    (ha : 0 < a) (hb : 0 < b) (xCount : b ≤ X) (yCount : a+1 ≤ Y)
    (xSum : (∑ j : Fin b, x j) = X) (ySum : (∑ i : Fin (a+1), y i) = Y)
    (size : host.card = hostOrder X Y (a+1) b)
    (Lhost : L ⊆ host) (Hhost : H ⊆ host) (cover : L ∪ H = host)
    (lowCap : ∀ z ∈ L, (outPool A host z).card < X+v)
    (hv : v ≤ X) (hu : u ≤ Y) (largest : u ≤ y 0 + (a+1)-1)
    (largeY : 2*X+2*(a+1) ≤ Y)
    (lowerH : 2*Y+2*arms (a+1) b+1 ≤ H.card+2*v)
    (highOut : ∀ z ∈ H, 2*X+Y+2*arms (a+1) b ≤ (outPool A host z).card+u)
    (floorGiven : ∀ z ∈ host, 2*y 0+2 ≤ (inPool A host z).card)
    (largeFloor : X+arms (a+1) b ≤ 2*y 0+2) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc (a+1) b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  let n1 := half X Y (a+1) b
  have hEq : n1 = X+Y+(a+1+b) := rfl
  have nPos : 0 < n1 := by omega
  have nRoom : 2*n1 ≤ host.card := by rw [size] <;> exact le_rfl
  obtain ⟨P⟩ := exists_star_of_twice A T true host n1 nPos nRoom
  let s := P.center
  have hs : s ∈ host := P.center_in
  have hPool : P.leaves ⊆ outPool A host s := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨P.leaves_in hz,P.edges z hz⟩
  have hn1 : n1 ≤ (outPool A host s).card := by
    have h := Finset.card_le_card hPool
    rwa [P.leaf_count] at h
  have hH := extreme_high_class X Y (a+1) b v H.card (by omega) hb hv largeY lowerH
  have hsH : s ∈ H := by
    have hm : s ∈ L ∪ H := by rwa [cover]
    apply (Finset.mem_union.mp hm).resolve_left
    intro hl
    exact (not_lt_of_ge (hH.2.trans hn1)) (lowCap s hl)
  have room : 2*((a+1)+b) ≤ (outPool A host s).card := by omega
  obtain ⟨c,hc,sr,qr,rootEq,rootS,rootQ⟩ :=
    extreme_large_core_seats A T host L H a b (X+v) ha hb s hsH Lhost Hhost
      cover lowCap hH.1 room
  have sink : ∀ j, X+(a+1+b) ≤ (inPool A host (qr j)).card :=
    fun j => largeFloor.trans (floorGiven _ (rootQ j).1)
  have others : ∀ i : Fin a, X+(a+1+b)+(Y-y 0) ≤
      (outPool A host (sr i.succ)).card := by
    intro i
    have hFloor := highOut _ (rootS i.succ).1
    have hh := (extreme_cleanup X Y (a+1) b u v (y 0) hv hu largest).2.1
    simp only [arms] at hFloor hh
    omega
  have pivot : X+(a+1+b)+Y ≤ (outPool A host (sr 0)).card := by
    rw [rootEq]
    omega
  exact fill_crossed_large_floor A T host x y c hc sr qr
    (fun i => ⟨Hhost (rootS i).1,(rootS i).2⟩) rootQ X Y xSum ySum sink others pivot

#print axioms Sumner.DiameterFour.card_low_indegree_subset
#print axioms Sumner.DiameterFour.card_low_outdegree_subset
#print axioms Sumner.DiameterFour.extreme_large_core_seats
#print axioms Sumner.DiameterFour.fill_crossed_large_floor
#print axioms Sumner.DiameterFour.extreme_large_host_embedding

end Sumner.DiameterFour
