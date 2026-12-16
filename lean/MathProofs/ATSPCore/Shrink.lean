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

variable (H E : V → V → Prop) (L : ℕ)

/-- Greedy deletion in the order of `l`. Any order listing every label works. -/
def witnessIn (l : List V) (S : Finset V) :=
  if Clean H E L S then ∅ else shrink (Clean H E L) l S

theorem witnessIn_spec {l : List V} (full : ∀ v, v ∈ l) :
    Obstructions (Clean H E L) (witnessIn H E L l) ∧
    ∀ S, (witnessIn H E L l S).card ≤ L+2 := by
  let P := Clean H E L
  have down : ∀ T U, P T → U ⊆ T → P U := fun _ _ h u => Clean.sub h u
  have properties (S : Finset V) :
      let B := witnessIn H E L l S
      B ⊆ S ∧ B.card ≤ L+2 ∧ (B = ∅ ↔ P S) ∧
        (B ≠ ∅ → ∀ U, U ⊆ S → P U → ∃ v ∈ B, v ∉ U) := by
    dsimp only [witnessIn]
    split
    next h => exact ⟨empty_subset _,by simp,iff_of_true rfl h,by simp⟩
    next h =>
      let B := shrink P l S
      have hb : ¬P B ∧ ∀ v ∈ l, v ∈ B → P (B.erase v) := shrink_spec down h
      obtain ⟨ss,sz,det,hit⟩ := obstruct H E L B
      have non : obstruction H E L B ≠ ∅ := mt det.mp hb.1
      have eq : B = obstruction H E L B := by
        apply Subset.antisymm _ ss
        intro v hv
        obtain ⟨u,hu,hn⟩ := hit non (B.erase v) (erase_subset ..)
          (hb.2 _ (full v) hv)
        have e : u = v := by
          by_contra ne
          exact hn (mem_erase.mpr ⟨ne,ss hu⟩)
        exact e ▸ hu
      have nz : B ≠ ∅ := eq.symm ▸ non
      refine ⟨shrinking ..,(congrArg Finset.card eq).trans_le sz,iff_of_false nz h,?_⟩
      intro _ U _ hu
      by_contra! all
      exact hb.1 (down U B hu (fun v hv => all v hv))
  exact ⟨⟨fun S => (properties S).2.2.1,fun S => (properties S).1,
    fun S => (properties S).2.2.2⟩,fun S => (properties S).2.1⟩

variable [Fintype V]

def witness (S : Finset V) := witnessIn H E L univ.toList S

theorem witness_spec : Obstructions (Clean H E L) (witness H E L) ∧
    ∀ S, (witness H E L S).card ≤ L+2 :=
  witnessIn_spec H E L (fun v => mem_toList.mpr (mem_univ v))

end ATSPCore
