import MathProofs.HasseJump.SlotPackedCost
import MathProofs.HasseJump.SlotBinary

/-! # Reading a size column for the binary slot walks

The generator supplies a fresh numeric grid for each prefix and the
requested column. Equality of words, including their high zeroes, allows
the same readout to implement the existing two walks and vertex decoder.
-/
namespace HasseJump.Clique.Slots.Packed
open HasseTreedepth Param CountWord
open Binary (Word)
open Packets (extent)

abbrev Column := Job × ℕ

def readColumn (q : Column) := block (2*q.1.1+1) q.2 (packed q.1)

theorem pts_readColumn {M : CostModel} : PTS M readColumn := by
  have n : PTS M fun q : Column => q.1.1 := PTS.fst.fst'
  exact pts_block (((PTS.const 2).mul n).add (PTS.const 1)) PTS.snd (PTS.fst.comp pts_packed)

private theorem same_word {a b : Word} (len : a.length = b.length)
    (eq : Binary.value a = Binary.value b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons e b =>
      have len' : a.length = b.length := Nat.succ.inj len
      rw [Binary.value,Binary.value] at eq
      have bit : c = e := by
        cases c <;> cases e
        · rfl
        · rw [Bool.toNat_false,Bool.toNat_true] at eq
          omega
        · rw [Bool.toNat_false,Bool.toNat_true] at eq
          omega
        · rfl
      subst e
      exact congrArg (List.cons c) (ih (b := b) len' (by omega))

noncomputable section
variable {K : Type} [DecidableEq K] {n : ℕ}

def column (t : Term (Fin n) K) (j : ℕ) (w : Word) : Column :=
  (prepare t ((questions (List.finRange n)).zip w).reverse,j)

theorem readColumn_eq {P : Poset} {t : Term (Fin P.code.N) K}
    (h : t.Presents true (Covers P.code.rel)) {j : ℕ} (hj : j ≤ P.code.N) (w : Word) :
    readColumn (column t j w) = Machine.reply t j w := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have pres : t.Presents true (fun x y => coversB P.code.rel x y = true) :=
    ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true P.code.rel).symm⟩
  apply same_word
  · rw [readColumn,block_length,Machine.reply_length]
    simp only [column,prepare_card,Fintype.card_fin]
  · let p := ((questions (List.finRange P.code.N)).zip w).reverse
    have bound : j < Fintype.card (Fin P.code.N)+1 := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hj
    rw [Machine.reply_value h,query_eq pres d hd]
    change Binary.value (block (2*(prepare t p).1+1) j (packed (prepare t p))) = _
    rw [prepare_card]
    exact field_eq pres d hd p bound

theorem column_time (M : CostModel) :
    ∃ (τ : Column → ℕ) (C e : ℕ), M.Runs readColumn τ ∧
      ∀ {K : Type} [DecidableEq K] [Fintype K] {n : ℕ} (t : Term (Fin n) K)
        (j : ℕ), j ≤ n → ∀ w, τ (column t j w) ≤ C * (extent n (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨τ,run,c,d,time⟩ := (pts_readColumn (M := M)).1
  obtain ⟨a,b,size⟩ := prepare_size
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  have bound : PolyIn (fun i : ℕ => a * (i+1)^b) id := ⟨a,b,fun _ => le_rfl⟩
  have inner : PolyIn (fun i : ℕ => a * (i+1)^b + i + 2) id :=
    (bound.add PolyIn.self).add (PolyIn.const 2)
  obtain ⟨C,e,h⟩ := PolyIn.comp (f := fun i : ℕ => a * (i+1)^b + i + 2) outer inner
  refine ⟨τ,C,e,run,?_⟩
  intro K _ _ n t j hj w
  let s := extent n (Fintype.card K) t.nodes
  have small : csize (column t j w) ≤ a * (s+1)^b + s + 2 := by
    have slack : 2*n+1 ≤ s := Nat.le_add_right _ _
    have cap := size t ((questions (List.finRange n)).zip w).reverse
    rw [Fintype.card_fin] at cap
    change csize _ ≤ a * (s+1)^b at cap
    rw [column,csize_prod,csize_nat]
    omega
  exact (time _).trans ((Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.succ_le_succ small) d)).trans (h s))

end
end HasseJump.Clique.Slots.Packed
