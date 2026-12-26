import MathProofs.ATSPCore.Augment

/-! Explicit bounded enumeration of the physical cuts, port witnesses,
endpoint pins and prescribed matching entries. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I α : Type}

lemma union_bound {β : Type} (S : Finset α) (f : α → Finset β) (b : ℕ)
    (h : ∀ x ∈ S, (f x).card ≤ b) : (S.biUnion f).card ≤ S.card * b := by
  calc
    _ ≤ ∑ x ∈ S, (f x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, b := sum_le_sum h
    _ = _ := by simp

section
variable [Fintype V]

def cutsOf (S : Finset V) (d s : ℕ) : Finset (Parts V) :=
  (S.powersetCard (d+s)).biUnion fun X =>
    (X.powersetCard d).biUnion fun E =>
      ((univ \ S).powersetCard d).image fun T => ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩

theorem cuts_count (S : Finset V) (d s : ℕ) :
    (cutsOf S d s).card ≤ S.card.choose (d+s) * ((d+s).choose d * (univ \ S).card.choose d) := by
  unfold cutsOf
  rw [← card_powersetCard (d+s) S]
  apply union_bound
  intro X hx
  have eq := (mem_powersetCard.mp hx).2
  rw [← eq,← card_powersetCard d X]
  apply union_bound
  intro E _
  exact card_image_le.trans (card_powersetCard ..).le

theorem cuts_complete {P : Parts V} {S : Finset V} {L : ℕ} (h : P.Shape S L) :
    P ∈ cutsOf S P.exits.card (P.suffix S).card := by
  let X := P.exits ∪ P.suffix S
  have sub : X ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with e|c
    · exact h.columns (mem_sdiff.mp e).1
    exact (mem_sdiff.mp c).1
  have dis : Disjoint P.exits (P.suffix S) :=
    disjoint_left.mpr fun x e c => (mem_sdiff.mp c).2 (mem_sdiff.mp e).1
  have out : P.sinks ⊆ univ \ S := by
    intro x hx
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hs => hn (h.core _ hr hs)⟩
  refine mem_biUnion.mpr ⟨X,mem_powersetCard.mpr ⟨sub,card_union_of_disjoint dis⟩,
    mem_biUnion.mpr ⟨P.exits,mem_powersetCard.mpr ⟨subset_union_left,rfl⟩,
    mem_image.mpr ⟨P.sinks,mem_powersetCard.mpr ⟨out,h.balance.symm⟩,?_⟩⟩⟩
  have mid : S \ X = P.U \ P.exits := by
    ext v
    have a : v ∈ P.U → v ∈ S := fun h' => h.columns h'
    simp only [X,Parts.suffix,mem_sdiff,mem_union]
    tauto
  have full : (P.U \ P.exits) ∪ P.exits = P.U := by
    exact sdiff_union_of_subset sdiff_subset
  obtain ⟨_,rr⟩ := P.recover h
  change Parts.mk ((S \ X) ∪ P.sinks) ((S \ X) ∪ P.exits) = P
  rw [mid,full,← rr]

lemma Parts.square {P : Parts V} {S : Finset V} {L : ℕ} (h : P.Shape S L) :
    P.R.card = P.U.card := by
  have a := card_sdiff_add_card_inter P.R P.U
  have b := card_sdiff_add_card_inter P.U P.R
  have c := h.balance
  unfold Parts.exits Parts.sinks at c
  rw [inter_comm P.U P.R] at b
  omega

end

/-- Up to k successive choices, with an explicit skip at each step. -/
def sequenceSet {β : Type} [DecidableEq β] (s : Finset α) (z : β) (put : α → β → β) : ℕ → Finset β
  | 0 => {z}
  | k+1 =>
    let r := sequenceSet s z put k
    r ∪ (s ×ˢ r).image (fun p => put p.1 p.2)

theorem sequence_count {β : Type} [DecidableEq β] (s : Finset α) (z : β) (put : α → β → β) (k : ℕ) :
    (sequenceSet s z put k).card ≤ (s.card+1)^k := by
  induction k with
  | zero => simp [sequenceSet]
  | succ k ih =>
    rw [sequenceSet,pow_succ']
    apply (card_union_le ..).trans
    refine (Nat.add_le_add (le_refl _) card_image_le).trans ?_
    rw [card_product,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) ih

lemma sequence_mono {β : Type} [DecidableEq β] {s : Finset α} {z : β} {put : α → β → β}
    {k n : ℕ} (h : k ≤ n) : sequenceSet s z put k ⊆ sequenceSet s z put n := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => rw [sequenceSet]; exact ih.trans subset_union_left

def smallSets (α : Type) [Fintype α] (k : ℕ) := sequenceSet univ (∅ : Finset α) insert k

theorem small_complete [Fintype α] (s : Finset α) {k : ℕ} (h : s.card ≤ k) :
    s ∈ smallSets α k := by
  suffices hs : s ∈ smallSets α s.card from sequence_mono h hs
  clear h
  induction s using Finset.induction_on with
  | empty => simp [smallSets,sequenceSet]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,smallSets,sequenceSet]
    exact mem_union_right _ (mem_image.mpr ⟨(x,s),mem_product.mpr ⟨mem_univ _,ih⟩,rfl⟩)

structure Fixed (V I : Type) where
  H : Finset V
  r : V → Option I
  t : V → V

def putRow (e : V × Option I × V) (a : Fixed V I) : Fixed V I :=
  ⟨insert e.1 a.H,fun v => if v = e.1 then e.2.1 else a.r v,
    fun v => if v = e.1 then e.2.2 else a.t v⟩

variable [Fintype V] [Fintype I]

def settings (V I : Type) [Fintype V] [Fintype I] (k : ℕ) : Finset (Fixed V I) :=
  sequenceSet univ ⟨∅,fun _ => none,id⟩ putRow k

lemma settings_complete (H : Finset V) (r : V → Option I) (t : V → V)
    {k : ℕ} (h : H.card ≤ k) :
    ∃ a ∈ settings V I k, a.H = H ∧ ∀ x ∈ H, a.r x = r x ∧ a.t x = t x := by
  suffices aux : ∃ a ∈ settings V I H.card, a.H = H ∧
      ∀ x ∈ H, a.r x = r x ∧ a.t x = t x by
    obtain ⟨a,ha,p⟩ := aux
    exact ⟨a,sequence_mono h ha,p⟩
  clear h
  induction H using Finset.induction_on with
  | empty => exact ⟨⟨∅,fun _ => none,id⟩,by simp [settings,sequenceSet],rfl,by simp⟩
  | @insert x H hx ih =>
    obtain ⟨a,ha,hh,ok⟩ := ih
    refine ⟨putRow (x,r x,t x) a,?_,by simp [putRow,hh],?_⟩
    · rw [card_insert_of_notMem hx,settings,sequenceSet]
      exact mem_union_right _ (mem_image.mpr ⟨((x,r x,t x),a),mem_product.mpr ⟨mem_univ _,ha⟩,rfl⟩)
    intro v hv
    rcases mem_insert.mp hv with rfl|m
    · simp [putRow]
    simpa [putRow,ne_of_mem_of_not_mem m hx] using ok v m

end ATSPCore
