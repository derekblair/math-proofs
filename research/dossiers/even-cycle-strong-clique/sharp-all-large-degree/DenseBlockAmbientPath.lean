import DenseBlockLift

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- In a covered, disjoint partition into singletons and pairs, the
difference between the size of the ground set and the size of the
partition is exactly the number of pairs. -/
theorem dense_block_count_pairs (S : Finset V) (P : Finset (Finset V))
    (hSub : ∀ U ∈ P, U ⊆ S)
    (hDis : ∀ U ∈ P, ∀ T ∈ P, U ≠ T → Disjoint U T)
    (hSize : ∀ U ∈ P, U.card = 1 ∨ U.card = 2)
    (hCover : ∀ a ∈ S, ∃ U ∈ P, a ∈ U) (l : List (Finset V))
    (hn : l.Nodup) (hMem : ∀ U ∈ l, U ∈ P) (hlen : l.length = P.card) :
    P.card + l.countP (fun U ↦ decide (U.card = 2)) = S.card := by
  classical
  have hEq : l.toFinset = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro U hu
      exact hMem U (List.mem_toFinset.mp hu)
    · simp [List.toFinset_card_of_nodup hn,hlen]
  have hPairs : (P.filter fun U ↦ U.card = 2).card =
      l.countP (fun U ↦ decide (U.card = 2)) := by
    rw [←hEq]
    exact List.Nodup.card_eq_countP hn
  have hU : P.biUnion id = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨U,hu,haU⟩ := Finset.mem_biUnion.mp ha
      exact hSub U hu haU
    · intro ha
      exact Finset.mem_biUnion.mpr (hCover a ha)
  have hD : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro U hu T ht hne
    exact hDis U hu T ht hne
  calc
    _ = P.card + (P.filter fun U ↦ U.card = 2).card := by rw [hPairs]
    _ = (∑ U ∈ P, (1 + if U.card = 2 then 1 else 0)) := by
      rw [Finset.sum_add_distrib, ←Finset.sum_filter]
      simp
    _ = (∑ U ∈ P, U.card) := by
      apply Finset.sum_congr rfl
      intro U hu
      rcases hSize U hu with h | h <;> simp [h]
    _ = _ := by
      have hh := Finset.card_biUnion hD
      rw [hU] at hh
      simpa only [id_eq] using hh.symm

/-- Contract (m) missing edges, take a spanning order, and expand each
pair through its own external common neighbor. The resulting simple
word has prescribed endpoints and exactly `S.card+m` vertices. -/
theorem dense_ambient_path_of_missing_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (hSZ : Disjoint S Z)
    (M : Finset (Sym2 V)) (hM : EdgeMatching Gᶜ M)
    (hIn : ∀ e ∈ M, ∀ a ∈ e, a ∈ S)
    (D : ℕ) (hcap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (m : ℕ) (hm : m+2 ≤ M.card) (hd : 4*D+3+m ≤ S.card)
    (hPool : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b →
        m ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card) :
    ∃ p : List V, PathDensity.InSetPath G.Adj (S∪Z) p ∧
      p.length = S.card+m ∧ p.head? = some x ∧ p.getLast? = some y := by
  classical
  obtain ⟨P,l,hC,hsub,hdis,ht,hcover,hpath,hlen,hx',hy'⟩ :=
    dense_block_order_of_missing_matching G S M hM hIn D hcap x y hx hy hxy m hm hd
  have hc := dense_block_count_pairs S P hsub hdis (by
    intro U hu
    rcases ht U hu with ⟨a,rfl⟩ | ⟨a,b,hab,rfl⟩
    · simp
    · simp [hab.ne]) hcover l hpath.1 hpath.2.2 hlen
  have hcount : l.countP (fun U ↦ decide (U.card = 2)) = m := by omega
  obtain ⟨p,hp,hpn,hpl,hph,hplast,hpm⟩ :=
    dense_block_lift_word G S Z hSZ m P hsub hdis ht
      (by
        intro U hU a b hab he
        exact hPool a (hsub U hU (by simp [he])) b (hsub U hU (by simp [he])) hab)
      l ∅ hpath (by simp [hcount])
  have hp0 : p ≠ [] := by intro he; simp [he,hlen,hcount] at hpl; omega
  refine ⟨p,⟨hpn,hp,?_⟩,by omega,?_,?_⟩
  · intro a ha
    rcases hpm a ha with ⟨U,hu,hau⟩ | ⟨haz,_⟩
    · exact Finset.mem_union_left _ (hsub U (hpath.2.2 U hu) hau)
    · exact Finset.mem_union_right _ haz
  · rw [List.head?_eq_some_head hp0]
    obtain ⟨U,hu,ha⟩ := hph (p.head hp0) (by rw [List.head?_eq_some_head hp0]; rfl)
    have he : ({x} : Finset V) = U := by simpa [hx'] using hu
    simpa [← he] using ha
  · rw [List.getLast?_eq_some_getLast hp0]
    obtain ⟨U,hu,ha⟩ := hplast (p.getLast hp0) (by rw [List.getLast?_eq_some_getLast hp0]; rfl)
    have he : ({y} : Finset V) = U := by simpa [hy'] using hu
    simpa [← he] using ha

#print axioms dense_block_count_pairs
#print axioms dense_ambient_path_of_missing_matching
end StrongCliqueWeighted
