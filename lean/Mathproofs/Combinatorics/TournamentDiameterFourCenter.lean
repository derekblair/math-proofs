import Mathproofs.Combinatorics.TournamentDiameterFourModerate

/-! Turning the two actual star queues into one fully crossed embedding. -/

namespace Sumner.DiameterFour

open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (Packed StarCopy star_queue_pack capacity)
open Sumner.SignedWing (AttachmentWitness WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Unpack one certified queue into individually indexed roots and leaves,
    retaining both their ambient memberships and their pairwise disjointness. -/
structure IndexedForest (A : V → V → Prop) (outgoing : Bool)
    (pool : Finset V) {n : ℕ} (d : Fin n → ℕ) where
  root : Fin n → V
  leaves : Fin n → Finset V
  root_mem : ∀ i, root i ∈ pool
  leaves_sub : ∀ i, leaves i ⊆ pool
  head_free : ∀ i, root i ∉ leaves i
  leaf_count : ∀ i, (leaves i).card = d i
  edges : ∀ i z, z ∈ leaves i → if outgoing then A (root i) z else A z (root i)
  disjoint : Pairwise (fun i j => Disjoint (insert (root i) (leaves i))
    (insert (root j) (leaves j)))

/-- The dependent recursive packing really yields a family of disjoint
    rooted copies, not merely a count of successfully used seats. -/
theorem indexed_forest_of_packed (outgoing : Bool) (pool : Finset V)
    (n : ℕ) (d : Fin n → ℕ) (p : Packed A outgoing pool (List.ofFn d)) :
    Nonempty (IndexedForest A outgoing pool d) := by
  induction n generalizing pool with
  | zero =>
    exact ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩⟩
  | succ n ih =>
    rw [List.ofFn_succ] at p
    cases p with
    | step C next =>
      obtain ⟨F⟩ := ih (pool := _) (d := fun i => d i.succ) next
      let roots : Fin (n+1) → V := Fin.cases C.center F.root
      let leaves : Fin (n+1) → Finset V := Fin.cases C.leaves F.leaves
      have r0 : roots 0 = C.center := rfl
      have l0 : leaves 0 = C.leaves := rfl
      have rS (i : Fin n) : roots i.succ = F.root i := rfl
      have lS (i : Fin n) : leaves i.succ = F.leaves i := rfl
      have used_sub (i : Fin n) :
          insert (F.root i) (F.leaves i) ⊆ pool \ StarCopy.used A C := by
        intro z hz
        rcases Finset.mem_insert.mp hz with h | h
        · exact h.symm ▸ F.root_mem i
        · exact F.leaves_sub i h
      have dis_head (i : Fin n) :
          Disjoint (insert C.center C.leaves) (insert (F.root i) (F.leaves i)) := by
        refine Finset.disjoint_left.mpr ?_
        intro z h₁ h₂
        exact (Finset.mem_sdiff.mp (used_sub i h₂)).2 h₁
      refine ⟨⟨roots,leaves,?_,?_,?_,?_,?_,?_⟩⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [r0]; exact C.center_in
        · rw [rS]; exact (Finset.mem_sdiff.mp (F.root_mem i)).1
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [l0]; exact C.leaves_in
        · rw [lS]
          exact fun z hz => (Finset.mem_sdiff.mp (F.leaves_sub i hz)).1
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa only [r0,l0] using C.center_not_leaf
        · simpa only [rS,lS] using F.head_free i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa only [l0] using C.leaf_count
        · simpa only [lS] using F.leaf_count i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa only [r0,l0] using C.edges
        · simpa only [rS,lS] using F.edges i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro h; exact (h rfl).elim
          · intro _
            simpa only [r0,l0,rS,lS] using dis_head j
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            simpa only [r0,l0,rS,lS] using (dis_head i).symm
          · intro h
            have hn : i ≠ j := fun e => h (congrArg Fin.succ e)
            simpa only [rS,lS] using F.disjoint hn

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

/-- Assemble two actual forests at one center. The roots and all four
    kinds of used seats are proved distinct, not inferred from a count. -/
theorem attach_crossed_forests (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) (c : V) (hc : c ∈ host)
    (S : IndexedForest A true (inPool A host c) y)
    (Q : IndexedForest A false (outPool A host c) x) :
    Nonempty (AttachmentWitness A (CrossArc a b) host (crossIn x) (crossOut y)) := by
  have hsr (j : Fin a) : S.root j ∈ host ∧ A (S.root j) c :=
    Finset.mem_filter.mp (S.root_mem j)
  have hqr (k : Fin b) : Q.root k ∈ host ∧ A c (Q.root k) :=
    Finset.mem_filter.mp (Q.root_mem k)
  have notS : c ∉ inPool A host c := fun hh => T.irrefl c (Finset.mem_filter.mp hh).2
  have notQ : c ∉ outPool A host c := fun hh => T.irrefl c (Finset.mem_filter.mp hh).2
  have sides : Disjoint (inPool A host c) (outPool A host c) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hi ho
    exact T.asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ho).2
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
          exact (notS ((congrArg (fun z => z ∈ inPool A host c) he.symm).mp (S.root_mem j))).elim
        | inr j =>
          change c = Q.root j at he
          exact (notQ ((congrArg (fun z => z ∈ outPool A host c) he.symm).mp (Q.root_mem j))).elim
    | some u =>
      cases v with
      | none =>
        cases u with
        | inl j =>
          change S.root j = c at he
          exact (notS ((congrArg (fun z => z ∈ inPool A host c) he).mp (S.root_mem j))).elim
        | inr j =>
          change Q.root j = c at he
          exact (notQ ((congrArg (fun z => z ∈ outPool A host c) he).mp (Q.root_mem j))).elim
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
      | inl j => exact (hsr j).1
      | inr j => exact (hqr j).1
  have ec (u v : CrossCore a b) (h : CrossArc a b u v) : A (f u) (f v) := by
    cases h with
    | source j => exact (hsr j).2
    | sink j => exact (hqr j).2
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
        exact ⟨(Finset.mem_filter.mp (Q.leaves_sub j hz)).1,Q.edges j z hz⟩
  have ho (k : CrossCore a b) (z : V) (hz : z ∈ O k) : z ∈ host ∧ A (f k) z := by
    cases k with
    | none => simp [O] at hz
    | some k => cases k with
      | inl j =>
        exact ⟨(Finset.mem_filter.mp (S.leaves_sub j hz)).1,S.edges j z hz⟩
      | inr j => simp [O] at hz
  have iPool (k : CrossCore a b) : I k ⊆ outPool A host c := by
    cases k with
    | none => simp [I]
    | some k => cases k with
      | inl j => simp [I]
      | inr j => exact Q.leaves_sub j
  have oPool (k : CrossCore a b) : O k ⊆ inPool A host c := by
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

/-- The actual queue-center embedding. Sorting is not part of this
    geometric implication: any given leaf ordering with enough queue
    capacity suffices. -/
theorem queue_center_embedding (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) (c : V) (hc : c ∈ host)
    (xp : ∀ k, 0 < x k) (yp : ∀ j, 0 < y j)
    (sourceRoom : capacity (List.ofFn y) ≤ (inPool A host c).card)
    (sinkRoom : capacity (List.ofFn x) ≤ (outPool A host c).card) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc a b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  have hY := star_queue_pack A T true (inPool A host c) (List.ofFn y)
    (by intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact yp i) sourceRoom
  have hX := star_queue_pack A T false (outPool A host c) (List.ofFn x)
    (by intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact xp i) sinkRoom
  obtain ⟨S⟩ := indexed_forest_of_packed A true _ a y hY
  obtain ⟨Q⟩ := indexed_forest_of_packed A false _ b x hX
  obtain ⟨W⟩ := attach_crossed_forests A T host x y c hc S Q
  exact W.toEmbedding

/-- Discharge the specific no-center hypothesis used in the moderate
    partition theorem from arbitrary global avoidance of the tree. -/
theorem no_queue_center_of_avoidance (T : Tournament A) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ) (xp : ∀ k, 0 < x k) (yp : ∀ j, 0 < y j)
    (avoid : ¬ ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc a b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val) :
    ∀ c ∈ host, ¬ (capacity (List.ofFn y) ≤ (inPool A host c).card ∧
      capacity (List.ofFn x) ≤ (outPool A host c).card) := by
  intro c hc h
  exact avoid (queue_center_embedding A T host x y c hc xp yp h.1 h.2)

#print axioms Sumner.DiameterFour.indexed_forest_of_packed
#print axioms Sumner.DiameterFour.attach_crossed_forests
#print axioms Sumner.DiameterFour.queue_center_embedding
#print axioms Sumner.DiameterFour.no_queue_center_of_avoidance

end Sumner.DiameterFour
