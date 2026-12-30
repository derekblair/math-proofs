import MathProofs.HasseJump.ExpressionCoreTraceTime
import MathProofs.HasseJump.ExpressionExteriorMinimum

/-! # A complete list at a given cut rank, without a size parameter

An empty terminal set always has at least the empty side as a completion.
Thus a positive cap gives an empty list exactly on overflow. Double until
the first nonempty result. The final cap is at most twice the output count.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Frontier.Transfer.Traversal (seek seek_spec)
open Cuts.Numeric (code Masks)
open Probe (cutRank)
open Profiles (target)

noncomputable def mass (p : Poset) (j : ℕ) := (sides p j ∅ ∅).card

def bank (p : Poset) (j b : ℕ) := enumerate p j b ([],[])

def fits (p : Poset) (j i : ℕ) := decide (0 < (bank p j (2^i)).length)

def exponent (p : Poset) (j : ℕ) := seek (fits p j) p.code.N 0

def directory (p : Poset) (j : ℕ) := bank p j (2^exponent p j)

variable (p : Poset) (j : ℕ)

theorem mass_positive : 0 < mass p j := by
  apply card_pos.mpr
  refine ⟨∅,mem_sides.mpr ⟨empty_inter _,?_⟩⟩
  exact (Probe.rank_le_load _ _).trans ((Cuts.load_le _ _).trans (Nat.zero_le j))

theorem mass_le : mass p j ≤ 2^p.code.N := by
  simpa only [mass,Fintype.card_finset,Fintype.card_fin] using card_le_univ (sides p j ∅ ∅)

theorem mass_mono : Monotone (mass p) := by
  intro i k le
  apply card_le_card
  intro A m
  obtain ⟨h,r⟩ := mem_sides.mp m
  exact mem_sides.mpr ⟨h,r.trans le⟩

theorem bank_spec {b : ℕ} (pos : 0 < b) :
    ((bank p j b).length = mass p j ∧ mass p j ≤ b ∧ Exact p j ∅ ∅ univ (bank p j b)) ∨
    (bank p j b = [] ∧ b < mass p j) := by
  have e : code (∅ : Finset (Fin p.code.N)) = [] :=
    List.length_eq_zero_iff.mp (by rw [Cuts.Numeric.code_length,card_empty])
  unfold bank
  rw [← e]
  rcases complete (p := p) (j := j) (Subset.refl (∅ : Finset (Fin p.code.N))) pos with
    ⟨ok,le⟩ | fail
  · exact .inl ⟨ok.length,ok.length.ge.trans le,ok⟩
  exact .inr fail

theorem bank_mem {b : ℕ} (pos : 0 < b) (A : Finset (Fin p.code.N)) :
    code A ∈ bank p j b ↔ cutRank (target false p) A ≤ j ∧ mass p j ≤ b := by
  have e : code (∅ : Finset (Fin p.code.N)) = [] :=
    List.length_eq_zero_iff.mp (by rw [Cuts.Numeric.code_length,card_empty])
  simpa only [e,mem_sides,empty_inter,true_and,eq_self_iff_true,mass,bank] using
    (enumerate_iff (A := A) (j := j) (Subset.refl (∅ : Finset (Fin p.code.N))) pos)

theorem fits_iff (i : ℕ) : fits p j i = true ↔ mass p j ≤ 2^i := by
  rw [fits,decide_eq_true_eq]
  rcases bank_spec p j (show 0 < 2^i from Nat.pow_pos (by decide)) with
    ⟨eq,le,_⟩ | ⟨e,big⟩
  · rw [eq]
    exact iff_of_true (mass_positive p j) le
  simp [e,big.not_ge]

theorem exponent_spec :
    exponent p j ≤ p.code.N ∧ mass p j ≤ 2^exponent p j ∧ 2^exponent p j ≤ 2*mass p j := by
  have existsCap : ∃ i : ℕ, mass p j ≤ 2^i := ⟨p.code.N,mass_le p j⟩
  let z := Nat.find existsCap
  have zn : z ≤ p.code.N := Nat.find_min' existsCap (mass_le p j)
  have best : mass p j ≤ 2^z := Nat.find_spec existsCap
  have least : exponent p j ≤ z ∧ fits p j (exponent p j) = true :=
    seek_spec _ _ _ z (Nat.zero_le _) (by omega) ((fits_iff p j z).mpr best)
  refine ⟨least.1.trans zn,(fits_iff p j _).mp least.2,
    (Nat.pow_le_pow_right (by decide) least.1).trans ?_⟩
  cases eq : z with
  | zero =>
    have := mass_positive p j
    rw [pow_zero]
    omega
  | succ i =>
    have lt : i < Nat.find existsCap := by change i < z; omega
    have small : 2^i < mass p j := Nat.lt_of_not_ge (Nat.find_min existsCap lt)
    rw [pow_succ]
    omega

theorem directory_spec :
    (directory p j).Nodup ∧ (directory p j).length = mass p j ∧
      ∀ A, code A ∈ directory p j ↔ cutRank (target false p) A ≤ j := by
  have le := (exponent_spec p j).2.1
  have pos : 0 < 2^exponent p j := Nat.pow_pos (by decide)
  rcases bank_spec p j pos with ⟨eq,_,ok⟩ | ⟨_,big⟩
  · exact ⟨ok.1,eq,fun A => (bank_mem p j pos A).trans (and_iff_left le)⟩
  exact (big.not_ge le).elim

end HasseJump.Clique.Search.Cores.Traces
