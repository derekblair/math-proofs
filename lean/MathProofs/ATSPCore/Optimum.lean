import MathProofs.ATSPCore.Solver
import Mathlib.Data.Nat.Log

/-! The returned integer is attained and is less than or equal to
every tour cost. The plain case takes just the off-diagonal factor data. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type}

def Factors (N : Network V I) (S : Finset V) (w : V → V → ℤ) :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (∃ i, N.emit u i ∧ N.accept i v ∧ N.F u i + N.K i v = w u v) ∧
      ∀ i, N.emit u i → N.accept i v → w u v ≤ N.F u i + N.K i v

variable {N : Network V I} {S : Finset V} {w D : V → V → ℤ}
  {E : V → V → Prop} {L : ℕ}

lemma Factors.represents (h : Factors N S w) :
    (N.overlay w S (fun _ _ => False) w).represents w := by
  intro u v ne
  constructor
  · by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · obtain ⟨i,a,b,c⟩ := (h u hu v hv ne).1
        exact ⟨some i,⟨⟨hu,a⟩,⟨hv,b⟩⟩,c⟩
      exact ⟨none,.inr (.inl hv),by simp [Network.charge,Network.overlay]⟩
    exact ⟨none,.inl hu,by simp [Network.charge,Network.overlay]⟩
  rintro (_|i) ok
  · simp [Network.charge,Network.overlay]
  exact (h _ ok.1.1 _ ok.2.1 ne).2 i ok.1.2 ok.2.2

variable [Fintype V]

lemma tour_exists (V : Type) [Fintype V] : ∃ σ : Perm V, Tour σ := by
  let m := fun _ : V => some ()
  have h : Connected m (1 : Perm V) := by
    intro A _ no
    by_cases e : A = ∅
    · exact .inl e
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    right
    apply eq_univ_of_forall
    intro y
    by_contra hy
    exact no _ _ hx hy ⟨(),rfl,rfl⟩
  obtain ⟨σ,ht,_⟩ := splice (P := fun _ => True) (by intros; trivial) _ trivial h
  exact ⟨σ,ht⟩

def Minimum (w : V → V → ℤ) (answer : Option ℤ) :=
  ∃ z : ℤ, answer = some z ∧ (∃ σ : Perm V, Tour σ ∧ tourCost w σ = z) ∧
    ∀ σ : Perm V, Tour σ → z ≤ tourCost w σ

lemma minimum_of_thresholds (a : Option ℤ)
    (h : ∀ z, Word.Le a z ↔ ∃ σ : Perm V, Tour σ ∧ tourCost w σ ≤ z) :
    Minimum w a := by
  obtain ⟨π,hπ⟩ := tour_exists V
  obtain ⟨z,eq,_⟩ := (h (tourCost w π)).mpr ⟨π,hπ,le_rfl⟩
  have lb (σ : Perm V) (ht : Tour σ) : z ≤ tourCost w σ := by
    obtain ⟨c,e,le⟩ := (h _).mpr ⟨σ,ht,le_rfl⟩
    exact (Option.some.inj (eq.symm.trans e)).trans_le le
  obtain ⟨σ,ht,le⟩ := (h z).mp ⟨z,eq,le_rfl⟩
  exact ⟨z,eq,⟨σ,ht,le_antisymm le (lb σ ht)⟩,lb⟩

def levels (S : Finset V) (L : ℕ) := Nat.clog 2 ((L+2)*(univ \ S).card)

variable [Nontrivial V] [Fintype I]

theorem solver_minimum (hd : starts E S (L+1) = ∅)
    (big : (L+1) * (univ \ S).card < S.card)
    (hw : (N.overlay w S E D).represents w) :
    Minimum w (solve (N.overlay w S E D) S L (levels S L)) :=
  minimum_of_thresholds _ (solver_correct hd big hw (Nat.le_pow_clog (by decide) _))

theorem plain_minimum (h : Factors N S w) (hp : 2 * (univ \ S).card ≤ S.card) :
    Minimum w (solve (N.overlay w S (fun _ _ => False) w) S 0 (levels S 0)) := by
  apply solver_minimum _ _ h.represents
  · simp [starts]
  have ht := card_sdiff_add_card_inter (univ : Finset V) S
  rw [univ_inter,card_univ] at ht
  have := Fintype.one_lt_card (α := V)
  omega

end ATSPCore
