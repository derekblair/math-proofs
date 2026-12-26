import MathProofs.ATSPCore.Certificates

/-! Cut the tour at the final paid factor of each marked core run.
R and U are the physical row and column sets of the residual assignment.
Their differences give the sinks and exits without guessing a pairing. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type}

structure Parts (V : Type) where
  R : Finset V
  U : Finset V

namespace Parts
variable (P : Parts V)

def exits := P.U \ P.R
def sinks := P.R \ P.U
def middle := P.R ∩ P.U
def suffix (S : Finset V) := S \ P.U
def rows [Fintype V] := univ \ P.R
def letters [Fintype V] := univ \ P.U

structure Shape (S : Finset V) (L : ℕ) [Fintype V] : Prop where
  columns : P.U ⊆ S
  core : ∀ x ∈ P.R, x ∈ S → x ∈ P.U
  balance : P.exits.card = P.sinks.card
  paths : P.exits.card ≤ (univ \ S).card
  spill : P.exits.card + (P.suffix S).card ≤ (L+1) * (univ \ S).card
  room : 2 * P.exits.card + (P.suffix S).card ≤ S.card

theorem alphabet_size [Fintype V] {S : Finset V} {L : ℕ} (h : P.Shape S L) :
    P.letters.card = (univ \ S).card + (P.suffix S).card := by
  have := card_le_card h.columns
  have := card_le_univ S
  rw [letters,suffix,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset h.columns,card_univ]
  omega

/-- Together the three physical guesses recover both sides of the assignment. -/
theorem recover [Fintype V] {S : Finset V} {L : ℕ} (h : P.Shape S L) :
    P.U = S \ P.suffix S ∧ P.R = (P.U \ P.exits) ∪ P.sinks := by
  constructor
  · ext x
    have hx : x ∈ P.U → x ∈ S := fun hm => h.columns hm
    simp only [suffix,mem_sdiff]
    tauto
  · ext x
    simp only [exits,sinks,mem_union,mem_sdiff]
    tauto

end Parts

/-- A partial bijection. Values away from the row set are immaterial. -/
structure Bij (f : V → V) (R U : Finset V) : Prop where
  into : ∀ x ∈ R, f x ∈ U
  inj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y
  onto : ∀ y ∈ U, ∃ x ∈ R, f x = y

structure Matching (N : Network V I) (P : Parts V) (m : V → Option I) (f : V → V) : Prop where
  bij : Bij f P.R P.U
  valid : ∀ x ∈ P.R, N.allowed x (f x) (m x)
  marks : ∀ x, x ∉ P.R → m x = none
  chain : ∀ x ∈ P.R, m x = none → f x ∈ P.R

/-- A row of a core prefix can reach an emitting row before leaving the core. -/
inductive Prefix (S : Finset V) (m : V → Option I) (σ : Perm V) : V → Prop
  | pay {v i} (hs : v ∈ S) (hm : m v = some i) : Prefix S m σ v
  | step {v} (hs : v ∈ S) (hn : Prefix S m σ (σ v)) : Prefix S m σ v

variable {N : Network V I} {S B : Finset V} {σ : Perm V} {m : V → Option I}
  {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ}

lemma Prefix.inside {x : V} (h : Prefix S m σ x) : x ∈ S := by
  cases h <;> assumption

variable [Fintype V]

/-- At most m additional labels can fail the walk test at each length. -/
lemma suffix_bound (sub : B ⊆ S)
    (step : ∀ x ∈ B, σ x ∈ S → σ x ∈ B ∧ E x (σ x)) (k : ℕ) :
    (B \ starts E S k).card ≤ k * (univ \ S).card := by
  induction k with
  | zero =>
    rw [starts,sdiff_eq_empty_iff_subset.mpr sub,card_empty,zero_mul]
  | succ k ih =>
    have inc : (B \ starts E S (k+1)).image σ ⊆ (B \ starts E S k) ∪ (univ \ S) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hx
      by_cases hs : σ x ∈ S
      · obtain ⟨hm,he⟩ := step x hb hs
        exact mem_union_left _ (mem_sdiff.mpr ⟨hm,fun h =>
          hn (mem_filter.mpr ⟨sub hb,_,h,he⟩)⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hs⟩)
    have hi := (card_le_card inc).trans (card_union_le ..)
    rw [card_image_of_injective _ σ.injective] at hi
    rw [Nat.succ_mul]
    omega

theorem physical_cut (hd : starts E S (L+1) = ∅)
    (hv : (N.overlay w S E D).valid m σ) :
    ∃ P : Parts V, P.Shape S L ∧ Matching (N.overlay w S E D) P m σ := by
  let R := univ.filter fun x => (∃ i, m x = some i) ∨ Prefix S m σ (σ x)
  let P : Parts V := ⟨R,R.image σ⟩
  have row (x : V) : x ∈ P.R ↔ (∃ i, m x = some i) ∨ Prefix S m σ (σ x) := by
    simp only [P,R,mem_filter,mem_univ,true_and]
  have col (x : V) : σ x ∈ P.U ↔ x ∈ P.R := by
    change σ x ∈ R.image σ ↔ x ∈ R
    simp only [mem_image,σ.injective.eq_iff,exists_eq_right]
  have paid (x : V) (i : I) (he : m x = some i) : x ∈ S ∧ σ x ∈ S := by
    have h := hv x
    rw [he,Network.allowed] at h
    exact ⟨h.1.1,h.2.1⟩
  have pre (x : V) (h : Prefix S m σ x) : x ∈ P.R := by
    cases h with
    | pay _ e => exact (row _).mpr (.inl ⟨_,e⟩)
    | step _ ht => exact (row _).mpr (.inr ht)
  have off (x : V) (hx : x ∉ P.R) : m x = none := by
    cases he : m x with
    | none => rfl
    | some i => exact (hx ((row _).mpr (.inl ⟨i,he⟩))).elim
  have chain (x : V) (hx : x ∈ P.R) (hm : m x = none) : σ x ∈ P.R := by
    rcases (row x).mp hx with ⟨i,hi⟩|h
    · simp [hm] at hi
    exact pre _ h
  have sub : P.U ⊆ S := by
    intro y hy
    obtain ⟨x,rfl⟩ := σ.surjective y
    rcases (row x).mp ((col _).mp hy) with ⟨i,hi⟩|h
    · exact (paid x i hi).2
    exact h.inside
  have core (x : V) (hx : x ∈ P.R) (hs : x ∈ S) : x ∈ P.U := by
    obtain ⟨y,rfl⟩ := σ.surjective x
    apply (col _).mpr
    apply (row _).mpr
    right
    rcases (row _).mp hx with ⟨i,hi⟩|h
    · exact .pay hs hi
    exact .step hs h
  have eq : P.U.card = P.R.card := card_image_of_injective _ σ.injective
  have bal : P.exits.card = P.sinks.card := by
    rw [Parts.exits,Parts.sinks,card_sdiff,card_sdiff,inter_comm P.R P.U,eq]
  have outside (x : V) (hx : x ∈ P.sinks) : x ∉ S := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact fun hs => b (core x a hs)
  have sinks : P.sinks ⊆ univ \ S :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _,outside x hx⟩
  have enough : P.sinks.image σ ⊆ P.middle := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hr := (mem_sdiff.mp hx).1
    have hn : m x = none := by
      cases he : m x with
      | none => rfl
      | some i => exact (outside x hx (paid x i he).1).elim
    exact mem_inter.mpr ⟨chain x hr hn,(col x).mpr hr⟩
  have room := card_le_card enough
  rw [card_image_of_injective _ σ.injective] at room
  have parts : P.exits.card + P.middle.card = P.U.card := by
    rw [Parts.exits,Parts.middle,inter_comm P.R P.U,card_sdiff_add_card_inter]
  have size : (P.suffix S).card = S.card - P.U.card := card_sdiff_of_subset sub
  have le := card_le_card sub
  have spill : (S \ P.R).card ≤ (L+1) * (univ \ S).card := by
    have step (x : V) (hx : x ∈ S \ P.R) (hs : σ x ∈ S) :
        σ x ∈ S \ P.R ∧ E x (σ x) := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      have h := hv x
      rw [off _ b,Network.allowed] at h
      refine ⟨mem_sdiff.mpr ⟨hs,?_⟩,h.resolve_left (not_not.mpr a) |>.resolve_left (not_not.mpr hs)⟩
      intro hr
      apply b
      apply (row _).mpr
      right
      rcases (row _).mp hr with ⟨i,hi⟩|ht
      · exact .pay hs hi
      exact .step hs ht
    simpa only [hd,sdiff_empty] using suffix_bound sdiff_subset step (L+1)
  have split : P.exits.card + (P.suffix S).card = (S \ P.R).card := by
    have inter : S ∩ P.R = P.middle := by
      ext x
      simp only [Parts.middle,mem_inter]
      exact ⟨fun h => ⟨h.2,core _ h.2 h.1⟩,fun h => ⟨sub h.2,h.1⟩⟩
    have h := card_sdiff_add_card_inter S P.R
    rw [inter] at h
    omega
  refine ⟨P,⟨sub,core,bal,bal.trans_le (card_le_card sinks),split.trans_le spill,by omega⟩,
    ⟨⟨fun x h => (col x).mpr h,fun _ _ _ _ e => σ.injective e,?_⟩,fun x _ => hv x,off,chain⟩⟩
  intro y hy
  obtain ⟨x,rfl⟩ := σ.surjective y
  exact ⟨x,(col x).mp hy,rfl⟩

end ATSPCore
