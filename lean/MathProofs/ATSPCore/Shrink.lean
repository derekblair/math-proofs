import MathProofs.ATSPCore.Clamp

/-! Recover a small obstruction using only the decision test. A
label once found necessary remains necessary as the set shrinks. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V : Type}

lemma starts_subdomain {S U : Finset V} (s : U ⊆ S) (E : V → V → Prop) (k : ℕ) :
    starts E U k ⊆ starts E S k := by
  induction k with
  | zero => exact s
  | succ k ih =>
    intro x hx
    obtain ⟨hs,v,hv,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨s hs,v,ih hv,he⟩

lemma Clean.sub {H E : V → V → Prop} {L : ℕ} {S U : Finset V}
    (h : Clean H E L S) (s : U ⊆ S) : Clean H E L U := by
  have sub := starts_subdomain s E (L+1)
  rw [h.2] at sub
  exact ⟨fun u hu v hv => h.1 _ (s hu) _ (s hv),Subset.antisymm sub (empty_subset _)⟩

variable [DecidableEq V]

def prune (P : Finset V → Prop) (v : V) (S : Finset V) :=
  if P (S.erase v) then S else S.erase v

def shrink (P : Finset V → Prop) : List V → Finset V → Finset V
  | [], S => S
  | v::l, S => shrink P l (prune P v S)

variable {P : Finset V → Prop} {l : List V} {S : Finset V}

lemma shrinking (P : Finset V → Prop) (l : List V) (S : Finset V) :
    shrink P l S ⊆ S := by
  induction l generalizing S with
  | nil => exact Subset.rfl
  | cons v l ih =>
    rw [shrink]
    apply (ih _).trans
    unfold prune
    split
    · exact Subset.rfl
    exact erase_subset v S

theorem shrink_spec (down : ∀ S U, P S → U ⊆ S → P U) (bad : ¬P S) :
    ¬P (shrink P l S) ∧ ∀ v ∈ l, v ∈ shrink P l S → P ((shrink P l S).erase v) := by
  induction l generalizing S with
  | nil => simp [shrink,bad]
  | cons v l ih =>
    rw [shrink]
    have still : ¬P (prune P v S) := by unfold prune; split <;> assumption
    obtain ⟨a,b⟩ := ih still
    refine ⟨a,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq|mem
    · subst u
      unfold prune
      split
      next h =>
        exact fun _ => down _ _ h (erase_subset_erase _ (shrinking P l S))
      next h =>
        have ss := shrinking P l (S.erase v)
        have ne : v ∉ shrink P l (S.erase v) := fun hv => notMem_erase _ _ (ss hv)
        exact fun hv => (ne hv).elim
    exact b u mem

variable (P : Finset V → Prop)

/-- The greedy deletion witness for an arbitrary predicate. Any order listing
every label works. -/
def witnessOf (l : List V) (S : Finset V) :=
  if P S then ∅ else shrink P l S

variable {P}

/-- A downward-closed predicate whose minimal failures are small has a small
deletion witness. The empty set must be clean. -/
lemma witnessOf_spec {c : ℕ} {l : List V} (full : ∀ v, v ∈ l)
    (empty : P ∅) (down : ∀ S U, P S → U ⊆ S → P U)
    (small : ∀ B, ¬ P B → (∀ v ∈ B, P (B.erase v)) → B.card ≤ c) :
    Obstructions P (witnessOf P l) ∧ ∀ S, (witnessOf P l S).card ≤ c := by
  have properties (S : Finset V) :
      let B := witnessOf P l S
      B ⊆ S ∧ B.card ≤ c ∧ (B = ∅ ↔ P S) ∧
        (B ≠ ∅ → ∀ U, U ⊆ S → P U → ∃ v ∈ B, v ∉ U) := by
    dsimp only [witnessOf]
    split
    next h => exact ⟨empty_subset _,by simp,iff_of_true rfl h,by simp⟩
    next h =>
      let B := shrink P l S
      have hb : ¬P B ∧ ∀ v ∈ l, v ∈ B → P (B.erase v) := shrink_spec down h
      have nz : B ≠ ∅ := fun e => hb.1 (e ▸ empty)
      refine ⟨shrinking ..,small B hb.1 (fun v hv => hb.2 v (full v) hv),
        iff_of_false nz h,?_⟩
      intro _ U _ hu
      by_contra! all
      exact hb.1 (down U B hu (fun v hv => all v hv))
  exact ⟨⟨fun S => (properties S).2.2.1,fun S => (properties S).1,
    fun S => (properties S).2.2.2⟩,fun S => (properties S).2.1⟩

variable {bad : Finset V → Finset V}

/-- An obstruction map with at most `c` labels bounds the greedy witness: a
failure whose single deletions are all clean is that obstruction itself. -/
lemma witnessOf_card (spec : Obstructions P bad) (card : ∀ S, (bad S).card ≤ c)
    (full : ∀ v, v ∈ l) (empty : P ∅) (down : ∀ S U, P S → U ⊆ S → P U) :
    Obstructions P (witnessOf P l) ∧ ∀ S, (witnessOf P l S).card ≤ c :=
  witnessOf_spec full empty down fun B failed each => by
    have non : bad B ≠ ∅ := mt (spec.detect B).mp failed
    have eq : B = bad B := by
      apply Subset.antisymm _ (spec.inside B)
      intro v hv
      obtain ⟨u,hu,hout⟩ := spec.hit B non (B.erase v) (erase_subset ..) (each v hv)
      have e : u = v := by
        by_contra ne
        exact hout (mem_erase.mpr ⟨ne,spec.inside B hu⟩)
      exact e ▸ hu
    exact (congrArg Finset.card eq).trans_le (card B)

variable (H E : V → V → Prop) (L : ℕ)

/-- Greedy deletion in the order of `l`. Any order listing every label works. -/
def witnessIn (l : List V) (S : Finset V) :=
  witnessOf (Clean H E L) l S

omit [DecidableEq V] in
/-- The empty set is clean. -/
lemma clean_empty : Clean H E L ∅ :=
  ⟨fun u hu => absurd hu (notMem_empty u),by simp [starts]⟩

omit [DecidableEq V] in
/-- The walk obstruction: a forbidden pair or a traced walk. -/
lemma obstruction_obstructions : Obstructions (Clean H E L) (obstruction H E L) := by
  refine ⟨fun S => ?_,fun S => ?_,fun S hb U sub good => ?_⟩
  · obtain ⟨_,_,det,_⟩ := obstruct H E L S
    exact det
  · obtain ⟨ss,_,_,_⟩ := obstruct H E L S
    exact ss
  · obtain ⟨_,_,_,hit⟩ := obstruct H E L S
    exact hit hb U sub good

omit [DecidableEq V] in
lemma obstruction_card (S : Finset V) : (obstruction H E L S).card ≤ L+2 := by
  obtain ⟨_,sz,_,_⟩ := obstruct H E L S
  exact sz

theorem witnessIn_spec {l : List V} (full : ∀ v, v ∈ l) :
    Obstructions (Clean H E L) (witnessIn H E L l) ∧
    ∀ S, (witnessIn H E L l S).card ≤ L+2 :=
  witnessOf_card (obstruction_obstructions H E L) (obstruction_card H E L) full (clean_empty H E L)
    (fun _ _ h s => Clean.sub h s)

variable [Fintype V]

def witness (S : Finset V) := witnessIn H E L univ.toList S

theorem witness_spec : Obstructions (Clean H E L) (witness H E L) ∧
    ∀ S, (witness H E L S).card ≤ L+2 :=
  witnessIn_spec H E L (fun v => mem_toList.mpr (mem_univ v))

end ATSPCore
