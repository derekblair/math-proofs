import HassePointDispatch

/-! Prepare both shifts from the same offset, leaving the odometer untouched. -/
namespace HasseCounting.Stack.SampleSweep
open CoMoMRecursiveEvaluator Arith Routines Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def offsetState (v : Store Reg) (W : ℕ) (xs : List ℕ) (pos neg : List Bool) : Store Reg
  | .pw => unary W
  | .source => ulist xs
  | .work i => if i = 1 then pos else if i = 2 then neg else v (.work i)
  | .base | .den | .save | .one | .total | .tmp | .aux
  | .a | .b | .c | .d | .e | .f | .g => []
  | x => v x

def signedDigit : Flow Reg :=
  .seq (moveRun source den) <|
  .seq (natWordFlow alu pw base den save one total tmp aux) <|
  .seq (dropAll den) <|
  .seq (copyWord total (work 1) tmp aux) <|
  .seq (moveWord total a tmp) <|
  .seq (negFlow alu) (moveWord c (work 2) tmp)

def signedWords (W : ℕ) (f : ℕ → ℤ) (xs : List ℕ) :=
  (xs.reverse.map (fun n => enc W (f n))).flatten

def signedCost (w : ℕ) (xs : List ℕ) :=
  xs.sum * (9*(w+1)+13) + xs.length * (16*w+37) + 1

theorem signedScan_runs (v : Store Reg) (w : ℕ) (xs : List ℕ) (pos neg : List Bool) :
    Runs (.loop (peekCode source) signedDigit) (offsetState v (w+1) xs pos neg)
      (offsetState v (w+1) [] (signedWords (w+1) Nat.cast xs ++ pos)
        (signedWords (w+1) (fun n => -(n : ℤ)) xs ++ neg)) (signedCost w xs) := by
  induction xs generalizing pos neg with
  | nil =>
    simp only [signedCost,List.sum_nil,List.length_nil,zero_mul,zero_add]
    refine Runs.exit (Prod.ext rfl ?_)
    funext x; cases x <;> rfl
  | cons n xs ih =>
    let S := offsetState v (w+1)
    let s := S (n::xs) pos neg
    let q := s[source ↦ ulist xs][den ↦ unary n]
    have a1 := moveRun_runs (A := source) (B := den) (by decide)
      (s := s) (a := n) (r := ulist xs) rfl
    rw [show s den = List.nil from rfl,List.append_nil] at a1
    have a2 := natWordFlow_runs alu (W := pw) (W' := base) (N := den) (N' := save)
      (One := one) (C := total) (T := tmp) (T' := aux) (by decide) w n (s := q)
      rfl rfl rfl rfl rfl rfl (by
        intro A hA
        simp [Wiring.list,alu] at hA
        rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl) rfl rfl
    let p := enc (w+1) n
    let m := enc (w+1) (-(n : ℤ))
    let r := q[total ↦ p][den ↦ List.nil]
    have a3 := dropAll_eq (A := den) (unary n) (s := q[total ↦ p]) rfl
    have a4 := copyWord_runs (A := total) (B := work 1) (T := tmp) (T' := aux)
      (by decide) (s := r) rfl rfl
    rw [show r total = p from rfl, show r (work 1) = pos from rfl] at a4
    let l := r[work 1 ↦ p ++ pos]
    have a5 := moveWord_runs (A := total) (B := a) (T := tmp) (by decide) p (s := l) rfl rfl
    rw [show l a = List.nil from rfl,List.append_nil] at a5
    have a6 := negFlow_runs alu (by decide) (w+1) n (s := l[total ↦ List.nil][a ↦ p]) rfl rfl rfl
    let u := l[total ↦ List.nil][a ↦ p][a ↦ List.nil][c ↦ m]
    have a7 := moveWord_runs (A := c) (B := work 2) (T := tmp) (by decide) m (s := u) rfl rfl
    have eq : u[c ↦ List.nil][work 2 ↦ m ++ neg] = S xs (p ++ pos) (m ++ neg) := by
      funext x
      cases x with
      | work i =>
        by_cases h : i = 2
        · subst i; rfl
        by_cases h' : i = 1
        · subst i; rfl
        simp [u,l,r,q,s,S,offsetState,h,h']
      | _ => rfl
    rw [show u (work 2) = neg from rfl,eq] at a7
    have b1 := a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq a7)))))
    refine (Runs.again (Census.peek_ulist_cons source n xs (s := s) rfl) b1
      (ih (p ++ pos) (m ++ neg))).congr ?_ ?_
    · simp [signedWords,p,m,List.append_assoc]
    · simp only [signedCost,List.sum_cons,List.length_cons,length_unary,p,m,enc_length]
      ring

def digitsOf {r : ℕ} (a : Alphabet r → ℕ) :=
  List.ofFn (fun i => a ((Exec.number r).symm i))

theorem signedWords_eq (W r : ℕ) (a : Alphabet r → ℕ) (f : ℕ → ℤ) :
    signedWords W f (digitsOf a) = Child.packed W r (fun i => f (a i)) := by
  have e : (digitsOf a).map f = (Child.rows r (fun i => f (a i))).reverse := by
    apply List.ext_getElem
    · simp [digitsOf,Child.rows_length]
    intro i hi _
    have h : i < r := by simpa [digitsOf] using hi
    have he := rows_number r (fun i => f (a i)) ((Exec.number r).symm ⟨i,h⟩)
    simp only [Equiv.apply_symm_apply] at he
    simpa [digitsOf] using he.symm
  unfold Child.packed
  rw [← List.reverse_reverse (Child.rows r _),← e]
  simp [signedWords,List.map_reverse,Function.comp_def]

def signedOffsets : Flow Reg :=
  .seq (copyWord (work 3) source tmp aux) (.loop (peekCode source) signedDigit)

theorem signedOffsets_runs (v : Store Reg) (w r : ℕ) (a : Alphabet r → ℕ)
    (h : v (work 3) = ulist (digitsOf a)) :
    Runs signedOffsets (offsetState v (w+1) [] [] [])
      (offsetState v (w+1) [] (Child.packed (w+1) r (fun i => a i))
        (Child.packed (w+1) r (fun i => -(a i : ℤ))))
      (3*(CoMoMContraction.deg a + r)+3 +
        (CoMoMContraction.deg a * (9*(w+1)+13) + r*(16*w+37) + 1)) := by
  let s := offsetState v (w+1) [] [] []
  have cp := copyWord_runs (A := work 3) (B := source) (T := tmp) (T' := aux)
    (by decide) (s := s) rfl rfl
  have eq : s[source ↦ ulist (digitsOf a)] = offsetState v (w+1) (digitsOf a) [] [] := by
    funext x; cases x <;> rfl
  rw [show s (work 3) = v (work 3) from rfl,h,show s source = List.nil from rfl,
    List.append_nil,eq] at cp
  have hs : (digitsOf a).sum = CoMoMContraction.deg a := by
    rw [digitsOf,List.sum_ofFn]
    exact Equiv.sum_comp (Exec.number r).symm a
  refine (cp.seq (signedScan_runs v w (digitsOf a) [] [])).congr ?_ ?_
  · simp only [List.append_nil,signedWords_eq]
  · simp only [length_ulist,signedCost,hs,show (digitsOf a).length = r by simp [digitsOf]]

end HasseCounting.Stack.SampleSweep
