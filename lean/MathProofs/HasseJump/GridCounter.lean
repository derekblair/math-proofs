import MathProofs.HasseJump.GridReduction
import MathProofs.HasseJump.CountingBinary

/-! # Charging subtraction on an ordinary exact answer

There is no oracle for the suffix in these implications. One call
returns the entire number of winning matrices. The caller removes the
known offset, charging arithmetic in the bit lengths of both operands.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param CountProgram SignedDecisions
open WeightedCNF (Problem SharpW1 pull_count sum_time)
open AnchorOrder (Batch)

def byPalette (d : Bool) : Parameterized where
  I := Targets.Source
  size := csize
  param x := width d x.1

theorem bits_le (x : Targets.Source) : (count x).size ≤ x.1.code.N * x.1.code.N + 1 := by
  classical
  have h : count x ≤ 2 ^ (x.1.code.N * x.1.code.N) := by
    have bound := Finset.card_le_univ (Biclique.family x.1 x.2)
    simpa only [Selection,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul,count]
      using bound
  exact Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_succ (by decide)))

theorem bit_cost : PolyIn (fun x : Targets.Source => (count x).size) csize := by
  have n : PolyIn (fun x : Targets.Source => x.1.code.N) csize :=
    PolyIn.self.mono fun x => x.1.code.N_le_csize.trans (csize_fst_le x)
  exact ((n.mul n).add (PolyIn.const 1)).mono bits_le

theorem subtract_cost :
    PolyIn (fun q : Request => Op.cost (count q.val.1) q.val.2) csize := by
  have a : PolyIn (fun q : Request => csize q.val.1) csize :=
    PolyIn.self.mono fun q => csize_fst_le q.val
  have b : PolyIn (fun q : Request => q.val.2.size) csize :=
    PolyIn.self.mono fun q => (show q.val.2.size ≤ q.val.2 from Nat.size_le.mpr
      Nat.lt_two_pow_self).trans ((Nat.le_succ q.val.2).trans (csize_snd_le q.val))
  have z := ((PolyIn.comp (f := fun q : Request => q.val.1) bit_cost a).add b).add (PolyIn.const 1)
  simpa only [Op.cost,pow_two] using z.mul z

noncomputable def binaryCount (x : Targets.Source) := digits (count x).size 2 (count x)

theorem binary_size : PolyIn (fun x => csize (binaryCount x)) csize :=
  (((PolyIn.const 3).mul bit_cost).add (PolyIn.const 1)).mono fun x =>
    Batch.digit_size _ (count x)

variable {M : CostModel} {d : Bool}

theorem unpack_count (h : FPTComputable M (byPalette d) binaryCount) :
    FPTComputable M (byPalette d) count := by
  obtain ⟨_,write,hw⟩ := h
  obtain ⟨v,read,pv⟩ := (Batch.unpack_time (M := M)).1
  obtain ⟨a,e,b⟩ := PolyIn.comp (f := binaryCount) pv binary_size
  have hv : FPTBound (byPalette d) (fun x => v (binaryCount x)) := ⟨fun _ => a,e,b⟩
  exact ⟨_,M.of_eq (M.comp write read) (fun x =>
    (Batch.unpack_digits _ (count x) (Nat.size_le.mp le_rfl)).symm),sum_time hw hv⟩

theorem suffix_fpt (h : FPTComputable M (byPalette d) count) :
    FPTComputable M (base d) (suffix d).value := by
  obtain ⟨t,run,f,e,b⟩ := h
  obtain ⟨a,copy⟩ := M.ident (α := Request)
  have unpack := M.recode copy (g := fun x : Request => x.val) fun _ => rfl
  obtain ⟨l,left⟩ := M.fst (α := Targets.Source) (β := ℕ)
  obtain ⟨r,right⟩ := M.snd (α := Targets.Source) (β := ℕ)
  have input := M.comp unpack (M.pair (M.comp left run) right)
  have call : FPTBound (base d) (fun q => t q.val.1) := by
    refine ⟨f,e,fun q => (b q.val.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
    exact Nat.succ_le_succ (csize_fst_le q.val)
  have fixed : FPTBound (base d) (fun _ => a+l+r) := ⟨fun _ => a+l+r,0,fun _ => by simp⟩
  obtain ⟨c,j,p⟩ := subtract_cost
  have sub : FPTBound (base d) (fun q => Op.cost (count q.val.1) q.val.2) :=
    ⟨fun _ => c,j,p⟩
  obtain ⟨g,m,le⟩ := sum_time (sum_time fixed call) sub
  have calcSuffix := M.comp input (M.arith Op.sub)
  refine ⟨_,calcSuffix,g,m,fun q => le_trans ?_ (le q)⟩
  change a + (l + t q.val.1 + r) + Op.cost (count q.val.1) q.val.2 ≤
    a+l+r+t q.val.1+Op.cost (count q.val.1) q.val.2
  omega

theorem pull_exact (h : FPTComputable M (byPalette d) count) {P : Problem}
    (p : SharpW1 M P) : FPTComputable M P.base P.value := by
  obtain ⟨r⟩ := hard_count d p
  exact pull_count r (suffix_fpt h)

theorem pull_binary (h : FPTComputable M (byPalette d) binaryCount) {P : Problem}
    (p : SharpW1 M P) : FPTComputable M P.base P.value :=
  pull_exact (unpack_count h) p

end HasseJump.Clique.Grid
