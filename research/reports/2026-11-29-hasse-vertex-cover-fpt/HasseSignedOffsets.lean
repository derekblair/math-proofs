import HassePointDispatch

/-! Prepare both shifts from the same offset, leaving the odometer untouched. -/
namespace HasseCounting.Stack.SampleSweep
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open CoMoMRecursiveEvaluator Arith Routines Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def offsetState (v : Store Reg) (W : ℕ) (xs : List ℕ) (pos neg : List Bool) : Store Reg
  | .pw => unary W
  | .source => ulist xs
  | .work i => if i = 1 then pos else if i = 2 then neg else v (.work i)
  | .base | .den | .save | .one | .total | .tmp | .aux
  | .a | .b | .c | .d | .e | .f | .g => List.nil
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
      (offsetState v (w+1) List.nil (signedWords (w+1) Nat.cast xs ++ pos)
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
    Runs signedOffsets (offsetState v (w+1) List.nil List.nil List.nil)
      (offsetState v (w+1) List.nil (Child.packed (w+1) r (fun i => a i))
        (Child.packed (w+1) r (fun i => -(a i : ℤ))))
      (3*(CoMoMContraction.deg a + r)+3 +
        (CoMoMContraction.deg a * (9*(w+1)+13) + r*(16*w+37) + 1)) := by
  let s := offsetState v (w+1) List.nil List.nil List.nil
  have cp := copyWord_runs (A := work 3) (B := source) (T := tmp) (T' := aux)
    (by decide) (s := s) rfl rfl
  have eq : s[source ↦ ulist (digitsOf a)] = offsetState v (w+1) (digitsOf a) List.nil List.nil := by
    funext x; cases x <;> rfl
  rw [show s (work 3) = v (work 3) from rfl,h,show s source = List.nil from rfl,
    List.append_nil,eq] at cp
  have hs : (digitsOf a).sum = CoMoMContraction.deg a := by
    rw [digitsOf,List.sum_ofFn]
    exact Equiv.sum_comp (Exec.number r).symm a
  refine (cp.seq (signedScan_runs v w (digitsOf a) List.nil List.nil)).congr ?_ ?_
  · simp only [List.append_nil,signedWords_eq]
  · simp only [length_ulist,signedCost,hs,show (digitsOf a).length = r by simp [digitsOf]]

open Grid CoMoMContraction

theorem packed_length (w r : ℕ) (p : Alphabet r → ℤ) :
    (Child.packed w r p).length = r*w := by
  induction r with
  | zero => simp [Child.packed,Child.rows]
  | succ r ih =>
    change (enc w (p (CoMoMActualStep.active (Alphabet r))) ++ Child.packed w r (fun i => p (.inl i))).length = _
    rw [List.length_append,enc_length,ih,Nat.succ_mul,Nat.add_comm]

/-- Rebuild the shift on return so the recursive call owns both buffers. -/
def offsetShift (down : Bool) : Flow Reg :=
  .seq signedOffsets <|
  .seq (addTable pw base (work 0) (if down then work 2 else work 1)
    source den save tmp aux alu) <|
  .seq (dropAll (work 1)) (dropAll (work 2))

def shiftCost (w r M : ℕ) :=
  3*(M+r)+3 + (M*(9*(w+1)+13)+r*(16*w+37)+1) +
    (r*(25*(w+1)+23)+2 + (r*(w+1)+1 + (r*(w+1)+1)))

theorem offsetShift_runs (v : Store Reg) (w r : ℕ) (p : Alphabet r → ℤ)
    (a : Alphabet r → ℕ) (down : Bool) (h : v (work 3) = ulist (digitsOf a))
    (hp : v (work 0) = Child.packed (w+1) r p) :
    let s := offsetState v (w+1) List.nil List.nil List.nil
    Runs (offsetShift down) s
      (s[work 0 ↦ Child.packed (w+1) r
        (fun i => p i + if down then -(a i : ℤ) else (a i : ℤ))]) (shiftCost w r (deg a)) := by
  let pos := Child.packed (w+1) r (fun i => (a i : ℤ))
  let neg := Child.packed (w+1) r (fun i => -(a i : ℤ))
  let s := offsetState v (w+1) List.nil pos neg
  let q := fun i => if down then -(a i : ℤ) else (a i : ℤ)
  let out := Child.packed (w+1) r (fun i => p i + q i)
  have a1 := signedOffsets_runs v w r a h
  have a2 := Child.shift (I := pw) (J := base) (P := work 0)
    (B := if down then work 2 else work 1) (O := source) (C := den) (X := save)
    (T := tmp) (U := aux) (u := alu) (by cases down <;> decide) (Nat.succ_pos w) r p q
    (s := s) hp (by cases down <;> rfl) rfl rfl rfl rfl rfl rfl rfl (by
      intro A hA
      simp [Wiring.list,alu] at hA
      rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl)
  have a3 := dropAll_eq (A := work 1) pos (s := s[work 0 ↦ out]) rfl
  have a4 := dropAll_eq (A := work 2) neg (s := s[work 0 ↦ out][work 1 ↦ List.nil]) rfl
  refine (a1.seq (a2.seq (a3.seq a4))).congr ?_ ?_
  · funext x
    cases x with
    | work i =>
      by_cases h0 : i = 0
      · subst i; rfl
      by_cases h1 : i = 1
      · subst i; rfl
      by_cases h2 : i = 2
      · subst i; rfl
      simp [s,offsetState,h0,h1,h2]
    | _ => rfl
  · simp only [shiftCost,pos,neg,packed_length]

/-- A child body may change the result store, including its parent history.
It returns the shifted target and restores the current tuple for ascent. -/
theorem withOffset_runs (v u : Store Reg) (w r : ℕ) (p : Alphabet r → ℤ)
    (a : Alphabet r → ℕ) (h : v (work 3) = ulist (digitsOf a))
    (hu : u (work 3) = ulist (digitsOf a))
    (hp : v (work 0) = Child.packed (w+1) r p)
    {body : Flow Reg} {cost : ℕ}
    (child : RunsLE body
      ((offsetState v (w+1) List.nil List.nil List.nil)[work 0 ↦ Child.packed (w+1) r
        (CoMoMActualLoop.inactiveTarget p a)])
      ((offsetState u (w+1) List.nil List.nil List.nil)[work 0 ↦ Child.packed (w+1) r
        (CoMoMActualLoop.inactiveTarget p a)]) cost) :
    RunsLE (.seq (offsetShift true) (.seq body (offsetShift false)))
      (offsetState v (w+1) List.nil List.nil List.nil)
      ((offsetState u (w+1) List.nil List.nil List.nil)[work 0 ↦ Child.packed (w+1) r p])
      (2*shiftCost w r (deg a)+cost) := by
  let q := (CoMoMActualLoop.inactiveTarget p a : Alphabet r → ℤ)
  have d := offsetShift_runs v w r p a true h hp
  have eq : (fun i => p i + if true then -(a i : ℤ) else (a i : ℤ)) = q := by
    funext i; simp [q,sub_eq_add_neg]
  rw [eq] at d
  let t := u[work 0 ↦ Child.packed (w+1) r q]
  have b := offsetShift_runs t w r q a false hu (by simp [t])
  have ep : (fun i => q i + if false then -(a i : ℤ) else (a i : ℤ)) = p := by
    funext i; simp [q]
  have et : offsetState t (w+1) List.nil List.nil List.nil =
      (offsetState u (w+1) List.nil List.nil List.nil)[work 0 ↦ Child.packed (w+1) r q] := by
    funext x
    cases x with
    | work i =>
      by_cases hi : i = 0
      · subst i; rfl
      simp [offsetState,t,hi]
    | _ => rfl
  simp only [ep,et,Function.update_idem] at b
  exact ((d.le le_rfl).seq (child.seq (b.le le_rfl))).mono (by omega)

end HasseCounting.Stack.SampleSweep
