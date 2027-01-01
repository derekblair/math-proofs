import MathProofs.HasseJump.SixCycleReduction

/-! # Bit cost of the reduction to the unweighted jump number

In the project cost model graph indices and the oracle answer are unary.
The offset subtraction is charged on the actual answer, which is bounded
by the size of the constructed order.
-/

namespace HasseJump.SixCycle
open HasseTreedepth Param URMTreewidth

variable {M : CostModel}

private theorem pts_through :
    PTS M fun q : (Raw × ℕ × ℕ) × ℕ =>
      through q.1.1 (q.1.2.1 / 2) (q.1.2.2 / 2) q.2 := by
  have i : PTS M fun q : (Raw × ℕ × ℕ) × ℕ => q.1.2.1 / 2 :=
    PTS.fst.snd'.fst'.div (PTS.const 2)
  have j : PTS M fun q : (Raw × ℕ × ℕ) × ℕ => q.1.2.2 / 2 :=
    PTS.fst.snd'.snd'.div (PTS.const 2)
  have e : PTS M fun q : (Raw × ℕ × ℕ) × ℕ => q.1.1.2.getD q.2 (0,0) :=
    PTS.getD' PTS.fst.fst'.snd' PTS.snd (0,0)
  have a : PTS M fun q : (Raw × ℕ × ℕ) × ℕ => q.1.1.1 + 2*q.2 :=
    PTS.fst.fst'.fst'.add ((PTS.const 2).mul PTS.snd)
  have b := a.add (PTS.const 1)
  have uv := (PTS.eq' i e.fst').and' (PTS.eq' j e.snd')
  have ua := (PTS.eq' i e.fst').and' (PTS.eq' j a)
  have ab := (PTS.eq' i a).and' (PTS.eq' j b)
  have bv := (PTS.eq' i b).and' (PTS.eq' j e.snd')
  exact ((uv.or' ua).or' ab).or' bv

theorem pts_cell : PTS M fun q : Raw × ℕ × ℕ => cell q.1 q.2.1 q.2.2 := by
  have i : PTS M fun q : Raw × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : Raw × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  have scan : PTS M fun q : Raw × ℕ × ℕ =>
      (List.range q.1.2.length).any (through q.1 (q.2.1 / 2) (q.2.2 / 2)) :=
    pts_anyB (F := fun q : (Raw × ℕ × ℕ) × ℕ =>
      through q.1.1 (q.1.2.1 / 2) (q.1.2.2 / 2) q.2)
      (PTS.range' (PTS.length' PTS.fst.snd')) pts_through
  have parity := (PTS.eq' (i.mod (PTS.const 2)) (PTS.const 0)).and'
    (PTS.eq' (j.mod (PTS.const 2)) (PTS.const 1))
  exact parity.and' ((PTS.eq' (i.div (PTS.const 2)) (j.div (PTS.const 2))).or' scan)

/-- No assumptions about endpoint validity are needed to construct the rows. -/
theorem pts_matrix : PTS M matrix := by
  have indices : PTS M fun r : Raw => List.range (2 * (r.1 + 2 * r.2.length)) :=
    PTS.range' ((PTS.const 2).mul
      (PTS.fst.add ((PTS.const 2).mul (PTS.length' PTS.snd))))
  have rows : PTS M fun r : Raw =>
      Param.matrixOf (List.range (2 * (r.1 + 2 * r.2.length))) (cell r) :=
    PTS.matrixOf (rel := fun q : Raw × ℕ × ℕ => cell q.1 q.2.1 q.2.2) indices pts_cell.1
  refine rows.recode fun r => ?_
  change enc ((matrix r).N,rowsOf (matrix r).lt) =
    enc (Param.matrixOf (List.range (matrix r).N) (cell r))
  rw [rowsOf_eq_range (matrix r).lt (cell r) (fun _ _ => rfl),
    Param.matrixOf,List.length_range]

theorem pts_raw : PTS M Instance.raw :=
  PTS.ident.recode (g := Instance.raw) fun _ => rfl

theorem pts_reduce : PTS M Instance.reduce := by
  have h : PTS M Instance.target :=
    (pts_raw.comp pts_matrix).of_eq Instance.target_eq
  exact h.recode fun _ => rfl

theorem pts_decode : PTS M fun q : Raw × ℕ => decode q.1 q.2 :=
  PTS.snd.sub ((PTS.fst.fst'.add ((PTS.const 2).mul (PTS.length' PTS.fst.snd'))).sub
    (PTS.const 1))

theorem input_size : PolyIn (fun x : Instance => csize x) Instance.n := by
  refine ⟨4,3,fun x => ?_⟩
  have len : x.raw.2.length ≤ x.n * x.n := by
    simpa only [Instance.raw,List.length_map] using x.arc_bound
  have entry : ∀ p ∈ x.raw.2, csize p ≤ 2 * x.n + 1 := by
    intro p hp
    change p ∈ x.edges.map (fun e => (e.1.val,e.2.val)) at hp
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hp
    simp only [csize_prod,csize_nat]
    omega
  have h := (sum_map_le_of_mem entry).trans (Nat.mul_le_mul_right _ len)
  change csize (x.n,x.raw.2) ≤ _
  rw [csize_prod,csize_nat,csize_list]
  nlinarith [Nat.zero_le (x.n^3)]

theorem output_size (x : Instance) : x.reduce.val.code.N ≤ 4 * (x.n+1)^2 := by
  rw [Instance.target_size]
  nlinarith [x.arc_bound]

noncomputable def jumpValue (p : ShortOrder) := jumpNumber p.val

noncomputable def feedback (x : Instance) := dfvs x.graph

theorem answer_size : PolyIn (fun x : Instance => csize (x.raw,jumpValue x.reduce)) Instance.n := by
  have hj : PolyIn (fun x : Instance => csize (jumpValue x.reduce)) Instance.n := by
    refine ⟨5,2,fun x => ?_⟩
    change jumpValue x.reduce + 1 ≤ 5 * (x.n + 1)^2
    unfold jumpValue jumpNumber
    have le := (Nat.sub_le x.reduce.val.code.N 1).trans (output_size x)
    refine le_trans ?_ (le_of_eq (Nat.succ_mul 4 ((x.n + 1)^2)).symm)
    exact Nat.add_le_add ((Nat.sub_le _ _).trans le) (one_le_succ_pow x.n 2)
  exact (input_size.add hj).add (PolyIn.const 1)

/-- One call on the exact matrix. The polynomial overhead includes
decoding a result of bounded code size, either a value or a list. -/
theorem runs_decoded {Y Z : Type} [Code Y] [Code Z] {solve : ShortOrder → Y}
    {readOut : Raw × Y → Z} {t : ShortOrder → ℕ} (run : M.Runs solve t)
    (cost : PTS M readOut)
    (size : PolyIn (fun x : Instance => csize (x.raw,solve x.reduce)) Instance.n) :
    ∃ p, PolyIn p Instance.n ∧ M.Runs (fun x : Instance => readOut (x.raw,solve x.reduce))
      (fun x => p x + t x.reduce) := by
  obtain ⟨a,read,ra⟩ := (pts_raw (M := M)).1
  obtain ⟨b,build,rb⟩ := (pts_reduce (M := M)).1
  obtain ⟨c,post,rc⟩ := cost.1
  let data := fun x : Instance => (x.raw,solve x.reduce)
  have before := PolyIn.comp (f := fun x : Instance => x) (ra.add rb) input_size
  have after := PolyIn.comp (f := data) rc size
  refine ⟨_,before.add after,?_⟩
  refine M.mono (M.comp (M.pair read (M.comp build run)) post) ?_
  intro x
  change a x + (b x + t x.reduce) + c (data x) ≤ a x + b x + c (data x) + t x.reduce
  omega

theorem runs_feedback {t : ShortOrder → ℕ} (run : M.Runs jumpValue t) :
    ∃ p, PolyIn p Instance.n ∧ M.Runs feedback (fun x => p x + t x.reduce) := by
  obtain ⟨p,hp,machine⟩ := runs_decoded run pts_decode answer_size
  exact ⟨p,hp,M.of_eq machine (fun x => x.decode_jump.symm)⟩

end HasseJump.SixCycle
