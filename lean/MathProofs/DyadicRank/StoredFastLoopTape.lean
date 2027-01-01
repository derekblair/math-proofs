import MathProofs.DyadicRank.StoredFastLoopSample

/-! Guard-free transcript generation. There is no unused list, search
for a name or deletion. One normalized row is shared by the square
update and the record. The list of labels is in pivot order. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot

structure Record where
  target : ℕ
  norm : Array ℕ

structure Pass where
  result : Result
  tape : List Record

def normalize (q a : ℕ) (m v : Array ℕ) (i : ℕ) :=
  let inv := power q (Batch.bits q) (cell v i) (q-2)
  Array.ofFn fun y : Fin a => cell m (i*a+y.val) * inv % q

def clear (q a : ℕ) (m v u : Array ℕ) :=
  Array.ofFn fun k : Fin (a*a) =>
    (cell m k.val + q - cell v (k.val/a) * cell u (k.val%a) % q) % q

def drive (q : ℕ) (xs : List ℕ) : List (List ℕ) → Array ℕ → Pass
  | [], _ => ⟨⟨[],0⟩,[]⟩
  | c :: cs, m =>
    let a := xs.length
    let v := sample q a m c
    match (List.range a).find? (fun i => cell v i != 0) with
    | none =>
      let z := drive q xs cs m
      ⟨⟨z.result.kept,a + z.result.tests⟩,z.tape⟩
    | some i =>
      let u := normalize q a m v i
      let z := drive q xs cs (clear q a m v u)
      ⟨⟨xs[i]?.getD 0 :: z.result.kept,i+1 + z.result.tests⟩,⟨label a c,u⟩ :: z.tape⟩

def batch (q : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  drive q xs (columns xs.length (keys N t xs)) (identity xs.length)

theorem clear_eq (q a : ℕ) (m v : Array ℕ) (i : ℕ) :
    clear q a m v (normalize q a m v i) = update q a m v i := rfl

theorem sizes (q : ℕ) (xs : List ℕ) (cs : List (List ℕ)) (m : Array ℕ) :
    let z := drive q xs cs m
    z.tape.length = z.result.kept.length ∧ ∀ u ∈ z.tape, u.norm.size = xs.length := by
  induction cs generalizing m with
  | nil => simp [drive]
  | cons c cs ih =>
    simp only [drive]
    split
    · exact ih m
    · rename_i i _
      obtain ⟨hl,hw⟩ := ih (update q xs.length m (sample q xs.length m c) i)
      refine ⟨congrArg Nat.succ hl,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · simp [normalize]
      · exact hw u hu

variable {q a : ℕ} [Fact q.Prime]

theorem norm_eq {m v : Array ℕ} {P : Matrix (Fin a) (Fin a) (ZMod q)}
    {w : Fin a → ZMod q} (hm : Holds m P) (hv : ∀ x : Fin a, cell v x.val = (w x).val)
    (i : Fin a) (hi : w i ≠ 0) (k : Fin a) :
    cell (normalize q a m v i.val) k.val = (P i k / w i).val := by
  simp only [normalize,hv i,inverse_eq _ hi]
  rw [read_cell _ _ k.isLt]
  simp only [hm i k,← ZMod.val_mul,div_eq_mul_inv]

end DyadicRank.StoredBit.FastLoop.Pivot
