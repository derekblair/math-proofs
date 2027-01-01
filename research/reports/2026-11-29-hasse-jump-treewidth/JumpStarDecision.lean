import JumpStarReduction
import MathProofs.HasseTreedepth.Hardness

/-! # The decision consequence in the existing W[1] model

The decision problem uses the opposite input order, and includes k
in the size. The final comparison is charged in bits.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.AnchorOrder (Four fours countFour)
open HasseJump.Modulator (forests countTarget)

theorem answer_pos (g : GraphCode) (k : ℕ) :
    0 < answer (k,g) ↔ clique.Yes (g,k) := by
  classical
  change 0 < Nat.card {s : Finset (Fin g.m) // g.graph.IsNClique k s} ↔
    ∃ s : Finset (Fin g.m), g.graph.IsNClique k s
  rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.val,s.property⟩,fun ⟨s,h⟩ => ⟨⟨s,h⟩⟩⟩

theorem answer_bits (g : GraphCode) (k : ℕ) : (answer (k,g)).size ≤ g.m+1 := by
  classical
  apply Nat.size_le.mpr
  change Nat.card {s : Finset (Fin g.m) // g.graph.IsNClique k s} < _
  rw [Nat.card_eq_fintype_card]
  refine lt_of_le_of_lt (Fintype.card_subtype_le _) ?_
  rw [Fintype.card_finset,Fintype.card_fin,pow_succ]
  have pos : 0 < 2^g.m := Nat.pow_pos (by decide)
  omega

variable {M : CostModel}

theorem decision (h : FPTComputable M problem answer) : FPT M clique := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨a,zero⟩ := M.const (α := GraphCode × ℕ) (0 : ℕ)
  obtain ⟨b,k⟩ := M.snd (α := GraphCode) (β := ℕ)
  obtain ⟨c,g⟩ := M.fst (α := GraphCode) (β := ℕ)
  have alg := M.comp (M.pair zero (M.comp (M.pair k g) run)) M.lt
  refine ⟨fun x => decide (0 < answer (x.2,x.1)),
    fun x => decide_eq_true_iff.trans (answer_pos x.1 x.2),_,alg,
    fun i => a+b+c+f i+4,e+2,fun x => ?_⟩
  obtain ⟨G,i⟩ := x
  let s := G.m+i
  change a + (b+c+t (i,G)) + Op.cost 0 (answer (i,G)) ≤
    (a+b+c+f i+4)*(s+1)^(e+2)
  have time : t (i,G) ≤ f i * (s+1)^(e+2) := by
    have small : G.m+1 ≤ s+1 := Nat.succ_le_succ (Nat.le_add_right _ _)
    exact (bound (i,G)).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left small e).trans (succ_pow_le (by omega))))
  have test : Op.cost 0 (answer (i,G)) ≤ 4*(s+1)^(e+2) := by
    have width : (0 : ℕ).size + (answer (i,G)).size + 1 ≤ 2*(s+1) := by
      have := answer_bits G i
      have z : (0 : ℕ).size ≤ 0 := Nat.size_le.mpr Nat.lt_two_pow_self
      unfold s
      omega
    calc
      _ ≤ (2*(s+1))^2 := Nat.pow_le_pow_left width 2
      _ = 4*(s+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (succ_pow_le (by omega))
  have fixed : a+b+c ≤ (a+b+c)*(s+1)^(e+2) :=
    Nat.le_mul_of_pos_right _ (one_le_succ_pow _ _)
  rw [add_mul,add_mul (a+b+c) (f i)]
  omega

theorem w1_of_four (h : FPTComputable M fours countFour) :
    ∀ P, W1 M P → FPT M P := by
  intro P hP
  obtain ⟨R⟩ := w1Hard_clique M P hP
  exact R.fpt (decision (clique_fpt h))

theorem four_of_five (h : FPTComputable M forests countTarget) :
    FPTComputable M fours countFour := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨c,read⟩ := M.ident (α := Four)
  have forget := M.recode read (g := fun x : Four => x.val) fun _ => rfl
  have compute := M.comp forget run
  refine ⟨_,compute,fun i => c+f i,e,fun x => ?_⟩
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (one_le_succ_pow _ _)) (bound x.val)

theorem w1_of_five (h : FPTComputable M forests countTarget) :
    ∀ P, W1 M P → FPT M P :=
  w1_of_four (four_of_five h)

theorem w1_tree (h : FPTComputable treeModel fours countFour) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  w1_of_four h

#check w1_of_four
#check w1_of_five
#print axioms answer_pos
#print axioms answer_bits
#print axioms decision
#print axioms w1_of_four
#print axioms four_of_five
#print axioms w1_of_five
#print axioms w1_tree

end JumpStar.Matrix
