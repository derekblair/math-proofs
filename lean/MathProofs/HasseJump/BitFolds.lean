import MathProofs.HasseJump.BitTime

/-! # Sums and products with large intermediate values

Map first, then use the model's arithmetic instruction on each
accumulator. A zero late in a product does not erase any earlier cost.
-/

namespace HasseJump.BitPT
open HasseTreedepth Param

private def weight (xs : List ℕ) := (xs.map Nat.size).sum + xs.length

private theorem trace (o : Op) (h : ∀ a b, (o.eval a b).size ≤ a.size + b.size + 1)
    (xs : List ℕ) (a : ℕ) :
    (xs.foldl o.eval a).size ≤ a.size + weight xs ∧
    ∀ p ∈ foldAccs o.eval a xs, p.1.size + p.2.size + 1 ≤ a.size + weight xs := by
  induction xs generalizing a with
  | nil => simp [weight,foldAccs]
  | cons b xs ih =>
    have step := h a b
    have next := ih (o.eval a b)
    have w : weight (b :: xs) = b.size + 1 + weight xs := by
      simp only [weight,List.map_cons,List.sum_cons,List.length_cons]
      omega
    rw [w,List.foldl_cons,foldAccs]
    constructor
    · exact next.1.trans (by omega)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · dsimp only
        omega
      · exact (next.2 p hp).trans (by omega)

variable {A B : Type} [Code A] [Code B] {M : CostModel}

private theorem mapped (o : Op) (h : ∀ a b, (o.eval a b).size ≤ a.size + b.size + 1)
    (a : ℕ) {f : A × B → ℕ} (hf : BitPT M f) :
    BitPT M fun q : A × List B => (q.2.map fun b => f (q.1,b)).foldl o.eval a := by
  let xs := fun q : A × List B => q.2.map fun b => f (q.1,b)
  have width : PolyIn (fun q => a.size + weight (xs q)) csize := by
    refine (PolyIn.const a.size).add ((polyIn_sum_env hf.2).mono fun q => ?_)
    simp only [weight,xs,List.length_map,List.map_map,Function.comp_def]
    exact Nat.le_succ _
  have len : PolyIn (fun q => (xs q).length) csize := by
    refine PolyIn.self.mono fun q => ?_
    rw [show (xs q).length = q.2.length from List.length_map]
    exact length_le_csize_env _
  have prep : PT M fun q : A × List B => ((),a,xs q) :=
    (PT.const ()).pair ((PT.const a).pair hf.1.map)
  obtain ⟨u,make,pu⟩ := prep
  obtain ⟨c,read⟩ := M.snd (α := Unit) (β := ℕ × ℕ)
  have run := M.comp make (M.foldl (M.comp read (M.arith o)))
  refine ⟨⟨_,run,pu.add ?_⟩,width.mono fun q => (trace o h (xs q) a).1⟩
  refine (((len.mul ((PolyIn.const c).add (width.mul width))).add len).add
    (PolyIn.const 1)).mono fun q => ?_
  change ((foldAccs o.eval a (xs q)).map fun p => c + Op.cost p.1 p.2).sum +
    (xs q).length + 1 ≤ _
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  rw [← foldAccs_length o.eval a (xs q)]
  apply sum_map_le_of_mem
  intro p hp
  apply Nat.add_le_add_left
  rw [← pow_two]
  exact Nat.pow_le_pow_left ((trace o h (xs q) a).2 p hp) 2

private theorem aggregate (o : Op) (h : ∀ a b, (o.eval a b).size ≤ a.size + b.size + 1)
    (a : ℕ) {l : A → List B} {f : A → B → ℕ} (hl : PTS M l)
    (hf : BitPT M fun q : A × B => f q.1 q.2) :
    BitPT M fun x => ((l x).map (f x)).foldl o.eval a :=
  (mapped o h a hf).pre (PTS.ident.pair hl)

theorem prod {l : A → List B} {f : A → B → ℕ} (hl : PTS M l)
    (hf : BitPT M fun q : A × B => f q.1 q.2) :
    BitPT M fun x => ((l x).map (f x)).prod := by
  have eq (xs : List ℕ) (a : ℕ) : xs.foldl (· * ·) a = a * xs.prod := by
    induction xs generalizing a with
    | nil => simp
    | cons b xs ih => rw [List.foldl_cons,ih,List.prod_cons,mul_assoc]
  refine (aggregate .mul size_mul 1 (f := f) hl hf).of_eq fun x => ?_
  exact ((eq _ 1).trans (one_mul _)).symm

theorem sum {l : A → List B} {f : A → B → ℕ} (hl : PTS M l)
    (hf : BitPT M fun q : A × B => f q.1 q.2) :
    BitPT M fun x => ((l x).map (f x)).sum := by
  have eq (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
    induction xs generalizing a with
    | nil => simp
    | cons b xs ih => rw [List.foldl_cons,ih,List.sum_cons,add_assoc]
  refine (aggregate .add size_add 0 (f := f) hl hf).of_eq fun x => ?_
  exact ((eq _ 0).trans (zero_add _)).symm

theorem pow {f n : A → ℕ} (hf : BitPT M f) (hn : PTS M n) :
    BitPT M fun x => f x ^ n x := by
  refine (prod (f := fun x _ => f x) hn.range' (hf.pre PTS.fst)).of_eq fun x => ?_
  induction n x with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.prod_append,← ih,pow_succ]
    simp

theorem factorial {n : A → ℕ} (hn : PTS M n) : BitPT M fun x => (n x).factorial := by
  refine (prod (f := fun _ i => i+1) hn.range'
    (of_pts (PTS.snd.add (PTS.const 1)))).of_eq fun x => ?_
  induction n x with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.prod_append,← ih,Nat.factorial_succ]
    simp [mul_comm]

end HasseJump.BitPT
