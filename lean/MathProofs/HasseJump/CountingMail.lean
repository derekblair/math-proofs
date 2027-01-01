import MathProofs.HasseJump.CountingBitRun

/-! # Reducing arbitrary binary mail before collecting the residues

The numeric interpretation of a digit list can be exponentially large,
even with no entry above one. Reduce each line immediately. This gives
a polynomial bound for every mail input, including incorrect answers.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param Arithmetic

/-- Compute the residue directly from the supplied digits. -/
def reduceDigits (z : Tagged × List ℕ) : Report :=
  reduceLine (unbox z)

theorem pts_reduceDigits {M : CostModel} : PTS M reduceDigits := by
  have raw : PTS M fun q : Tagged => q.2.val.val := PTS.snd.recode fun _ => rfl
  have n : PTS M fun q : Tagged => fours.size q.2 :=
    (raw.fst'.comp pts_posetCode).comp pts_N
  have tag : PTS M fun z : Tagged × List ℕ => z.1.1 := PTS.fst.fst'
  have p : PTS M fun z : Tagged × List ℕ => modulus z.1.1 :=
    (tag.sub (PTS.const 1)).add (PTS.const 1)
  have val : BitPT M fun z : Tagged × List ℕ => unpack z.2 := unpack_time.pre PTS.snd
  have half : PTS M fun z : Tagged × List ℕ => fours.size z.1.2 / 2 :=
    (PTS.fst.comp n).div (PTS.const 2)
  exact tag.pair (half.pair (val.residue p (fun _ => Nat.succ_pos _)))

/-- The reader has no promise on mail length, tags or digit values.
The collected reports stay small even when the quotient is large. -/
theorem finish_digits {A : Type} [Code A] {M : CostModel} {data : A → Arithmetic.Data}
    (prep : PTS M data) :
    BitPT M fun z : A × Mail => finish data (z.1,z.2.map unbox) := by
  have rows : PTS M fun z : A × Mail => z.2.map reduceDigits :=
    PTS.snd.comp (PTS.map' pts_reduceDigits)
  refine (reconstruct_time.pre ((PTS.fst.comp prep).pair rows)).of_eq fun z => ?_
  simp only [finish,List.map_map] <;> rfl

end HasseJump.AnchorOrder.Batch

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch)

/-- Include only the actual mail size in addition to the source measure.
In particular there is no dependence on the unary size of decoded counts. -/
def withMail (P : Problem) : Parameterized where
  I := P.base.I × Batch.Mail
  size z := P.base.size z.1 + csize z.2
  param z := P.base.param z.1

variable {M : CostModel} {P Q : Problem} (r : JumpReduction M P)

def TotalMail : Prop :=
  FPTComputable M (withMail P) r.readBits ∧
  FPTBound (withMail P) (fun z => (r.readBits z).size)

theorem total_of_bitPT (read : BitPT M r.readBits)
    (code : PolyIn (fun x : P.base.I => csize x) P.base.size) : r.TotalMail := by
  have first : PolyIn (fun z : P.base.I × Batch.Mail => P.base.size z.1) (withMail P).size :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have second : PolyIn (fun z : P.base.I × Batch.Mail => csize z.2) (withMail P).size :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have small : PolyIn (fun z : P.base.I × Batch.Mail => csize z) (withMail P).size :=
    ((PolyIn.comp (f := Prod.fst) code first).add second).add (PolyIn.const 1)
  obtain ⟨c,e,b⟩ := PolyIn.comp (f := id) read.2 small
  exact ⟨FPTComputable.of_pt (P := withMail P) read.1 small,fun _ => c,e,b⟩

theorem lift_mail {t : P.base.I → ℕ} (h : FPTBound P.base t) :
    FPTBound (withMail P) (fun z => t z.1) := by
  obtain ⟨g,e,b⟩ := h
  exact ⟨g,e,fun z => (b z.1).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ (csize z.2))) e))⟩

theorem pull_mail (f : Parsimonious M P Q) {t : Q.base.I × Batch.Mail → ℕ}
    (h : FPTBound (withMail Q) t) :
    FPTBound (withMail P) (fun z => t (f.reduction.map z.1,z.2)) := by
  have second : FPTBound (withMail P) (fun z => csize z.2) := by
    refine ⟨fun _ => 1,1,fun z => ?_⟩
    rw [one_mul,pow_one]
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  obtain ⟨a,d,hsize⟩ := sum_time (lift_mail (P := P) f.reduction.size_le) second
  obtain ⟨g,e,ht⟩ := h
  exact ⟨fun k => Param.sup g (f.reduction.paramBound k) * (a k+1)^e,d*e,
    fun z => (ht (f.reduction.map z.1,z.2)).trans
      (query_bound g e (f.reduction.param_le z.1) (hsize z))⟩

theorem total_precompose (g : JumpReduction M Q) (h : g.TotalMail)
    (f : Parsimonious M P Q) : (g.precompose f).TotalMail := by
  obtain ⟨⟨_,read,cost⟩,bits⟩ := h
  obtain ⟨_,make,prep⟩ := f.reduction.computable
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨b,second⟩ := M.snd (α := P.base.I) (β := Batch.Mail)
  have fixed (c : ℕ) : FPTBound (withMail P) (fun _ => c) :=
    ⟨fun _ => c,0,fun _ => by simp⟩
  have time := sum_time (sum_time (fixed a) (lift_mail (P := P) prep)) (fixed b)
  have execute := M.comp (M.pair (M.comp first make) second) read
  exact ⟨⟨_,execute,
    sum_time time (pull_mail f cost)⟩,pull_mail f bits⟩

end HasseJump.WeightedCNF.JumpReduction
