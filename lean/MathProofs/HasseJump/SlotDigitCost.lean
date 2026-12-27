import MathProofs.HasseJump.SlotDigits
import MathProofs.HasseJump.SlotCompilerCost
import MathProofs.HasseJump.ForkCost

/-! # Cost of the two numerical catalogues

Both enumerations use one power bound. A request may ask for too
many tokens, so the dimension is capped before constructing vectors.
The remaining factor in the vector space bound pays for each word
and its list cells in the unary encoding.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param
open CountProgram.Targets (pts_classCount)

abbrev Padded := Frontier.PowerPad (fun q : ℕ × Job => 8*q.1+1) (fun q => 4*q.1)

def capped (k p : ℕ) := min p (4*k)

theorem power_allowance (k : ℕ) : (8*k+1)^(4*k) ≤ (allowance k)^2 := by
  have base : 8*k+1 ≤ (4*k+1)^2 := by nlinarith
  calc
    _ ≤ ((4*k+1)^2)^(4*k) := Nat.pow_le_pow_left base _
    _ = ((4*k+1)^(4*k))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (4*k)]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left _ _) _

private theorem fits_power (q : Padded) (p d : ℕ) (hd : d ≤ 2) :
    (d*capped q.val.1.1 p + 1)^(capped q.val.1.1 p) ≤ q.val.2 := by
  have dim : capped q.val.1.1 p ≤ 4*q.val.1.1 := min_le_right _ _
  have prod := Nat.mul_le_mul hd dim
  have base : d*capped q.val.1.1 p + 1 ≤ 8*q.val.1.1 + 1 := by omega
  exact ((Nat.pow_le_pow_left base _).trans
    (Nat.pow_le_pow_right (by omega) dim)).trans q.property

variable {M : CostModel} {A : Type} [Code A]

private theorem pts_vectors {b p z : A → ℕ} (a : PTS M b) (c : PTS M p) (v : PTS M z)
    (fit : ∀ i, (b i + 1)^(p i) ≤ z i) : PTS M fun i => vecs (b i) (p i) := by
  let pad := fun i => z i * (p i * (b i + 1) + 2) + 1
  have extra : PTS M pad :=
    (v.mul ((c.mul (a.add (PTS.const 1))).add (PTS.const 2))).add (PTS.const 1)
  have bound (i) : vecBound (b i) (p i) ≤ pad i :=
    Nat.succ_le_succ (Nat.mul_le_mul_right _ (fit i))
  have arg : PTS M fun i => (⟨((b i,p i),pad i),bound i⟩ : VecIn) :=
    ((a.pair c).pair extra).recode fun _ => rfl
  exact arg.comp pts_vecsP

private theorem pts_dense : PTS M dense := by
  have less : PTS M fun z : List ℕ × ℕ => z.1.filter fun y => decide (y < z.2) :=
    PTS.filter₂ (P := fun (z : List ℕ × ℕ) y => decide (y < z.2))
      PTS.fst (PTS.lt' PTS.snd PTS.fst.snd')
  exact pts_allB (F := fun z : List ℕ × ℕ => decide (lower z.1 z.2 = z.2))
    PTS.ident (PTS.eq' (less.comp pts_classCount) PTS.snd)

variable {q : A → Padded} {p n : A → ℕ}

private theorem pts_catalogue (d : ℕ) (hd : d ≤ 2) (a : PTS M q) (c : PTS M p) :
    PTS M fun i => catalogue d (capped (q i).val.1.1 (p i)) := by
  have u : PTS M fun i => (q i).val := a.recode fun _ => rfl
  have width : PTS M fun i => capped (q i).val.1.1 (p i) := by
    refine (c.sub (c.sub ((PTS.const 4).mul u.fst'.fst'))).of_eq fun i => ?_
    unfold capped
    omega
  have vectors := pts_vectors ((PTS.const d).mul width) width u.snd'
    (fun i => fits_power (q i) (p i) d hd)
  have readRanks : PTS M (ranks d) :=
    PTS.map₂ (F := fun _ (x : ℕ) => x / d) PTS.ident (PTS.snd.div (PTS.const d))
  exact PTS.filter₂ (P := fun _ l => dense (ranks d l)) vectors
    (PTS.snd.comp (readRanks.comp pts_dense))

theorem pts_orders (a : PTS M q) (c : PTS M p) :
    PTS M fun i => catalogue 1 (capped (q i).val.1.1 (p i)) :=
  pts_catalogue 1 (by decide) a c

theorem pts_rows (a : PTS M q) (b : PTS M n) (c : PTS M p) :
    PTS M fun i => rows (n i) (capped (q i).val.1.1 (p i)) := by
  have words := pts_catalogue 2 le_rfl a c
  exact PTS.flatMap₂ (F := fun i j =>
      (catalogue 2 (capped (q i).val.1.1 (p i))).map (List.cons j))
    (PTS.range' (b.add (PTS.const 1)))
    (PTS.map₂ (F := fun (z : A × ℕ) (l : List ℕ) => z.2 :: l) (pts_up words)
      (PTS.cons' PTS.fst.snd' PTS.snd))

end HasseJump.Clique.Slots.Syntax.Compiler
