import HasseOperandPlan
import HasseBankReady

/-! The active column and the leading block can be recovered without
an extra input table. Restriction drops the last numbered column and
each suspended caller contributes a whole number of words. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMContraction
  CoMoMActualStep CoMoMGenericMinors
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {M r w h t : ℕ} {s : Store Reg}

def sampleEntry (h t q p : ℕ) : ℤ :=
  Grid.acceptZ h q p + Grid.powerZ q p * (t : ℤ)

structure SampleData (h t w : ℕ) (D : Fin M → Alphabet r → ℚ) (s : Store Reg) : Prop where
  coreSize : s core = unary h
  pointWord : s z = enc (w+1) t
  columns : ∀ k j, D k j = (sampleEntry h t k.val (Exec.number r j).val : ℚ)
  suffix : ∃ xs, s (work 25) = cellWords (w+1) xs

theorem cellWords_append (W : ℕ) (xs ys : List ℤ) :
    cellWords W (xs ++ ys) = cellWords W xs ++ cellWords W ys := by
  simp [cellWords]

theorem BankReach.data {seed : FrameInv (Fin M)}
    (root : ∀ d A l q v, seed d A l q v → SampleData h t w A v)
    {d A l q v} (reach : BankReach seed w d A l q v) : SampleData h t w A v := by
  induction reach with
  | root a => exact root _ _ _ _ _ a
  | zero _ _ ih => exact ⟨ih.coreSize,ih.pointWord,fun k j => ih.columns k (.inl j),ih.suffix⟩
  | scalar _ _ ih => exact ⟨ih.coreSize,ih.pointWord,fun k j => ih.columns k (.inl j),ih.suffix⟩
  | @cell r D m P s _ _ j _ _ k ih =>
    refine ⟨ih.coreSize,ih.pointWord,fun i a => ih.columns i (.inl a),?_⟩
    obtain ⟨old,eq⟩ := ih.suffix
    let partialBlock := (slotValues m (inactiveD D) (shiftedP M (subTarget P) j)).drop (k.val+1)
    let earlier := bankValues (initialCell m (inactiveD D) (subTarget P)) (bankOrder M r j)
    refine ⟨partialBlock ++ (earlier ++ old),?_⟩
    change cellWords (w+1) partialBlock ++ (cellWords (w+1) earlier ++ s (work 25)) = _
    rw [eq,cellWords_append,cellWords_append]

theorem sampleData_of_reach (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    {d A l q v} (reach : BankReach (BankSeed I j t rest out) (width I - 1) d A l q v) :
    SampleData (Exec.core I).length t (width I - 1) A v := by
  apply BankReach.data _ reach
  intro d A l q v seeded
  cases seeded
  refine ⟨rfl,?_,?_,⟨[],rfl⟩⟩
  · have hi : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ width I)]
    rfl
  · intro k a
    unfold perturb Points.roundD Points.roundB sampleEntry
    rw [Grid.matrix_accept,Grid.integer_power,← Points.pick_length I j,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,mul_comm (t : ℚ)]
    rfl

theorem SampleData.activeColumn {D : Fin M → Alphabet (r+1) → ℚ}
    (data : SampleData h t w D s) {zeta : Fin M → ℤ}
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k) (k : Fin M) :
    zeta k = sampleEntry h t k.val r := by
  apply Int.cast_injective (α := ℚ)
  rw [← hz]
  exact data.columns k (active (Alphabet r))

/-- The odometer visits the zero tuple last, even for an empty alphabet.
The bank prepends accepted blocks, so its first M records are the origin. -/
theorem bankOrder_origin (M r : ℕ) :
    bankOrder M r ((M+1)^r) = 0 :: bankOrder M r ((M+1)^r-1) := by
  let j := (M+1)^r-1
  have hj : (M+1)^r = j+1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos M))).symm
  have hd : deg (roundOffset M r j) = 0 := by
    rw [roundDegree]
    simp [tuple,j,unrank_zero]
  have hz : roundOffset M r j = 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := roundOffset M r j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd.le)
  calc
    bankOrder M r ((M+1)^r) = bankOrder M r (j+1) := congrArg (bankOrder M r) hj
    _ = 0 :: bankOrder M r j := by rw [bankOrder,ite_eq_left (hd.le.trans (Nat.zero_le _)),hz]

theorem level_origin (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ) :
    ∃ tail, levelBits W f ++ cellWords W old = cellWords W (List.ofFn (f 0) ++ tail) := by
  refine ⟨bankValues f (bankOrder M r ((M+1)^r-1)) ++ old,?_⟩
  rw [levelBits,bankOrder_origin,← cellWords_append]
  simp [bankValues,List.append_assoc]

end HasseCounting.Stack.SampleSweep
