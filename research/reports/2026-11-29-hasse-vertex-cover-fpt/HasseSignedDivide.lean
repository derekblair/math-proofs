import HasseALU

/-! Exact signed division on the register file. Read both signs, replace
each operand by its magnitude, run the unsigned restoring division and
negate the quotient when the signs differ. The remainder is discarded,
so the operation is intended for exact quotients. Every scratch stack is
empty again at the exit and the cost is exact for each pair of signs. -/
namespace HasseCounting.Stack.Routines
open HasseCounting.Stack

inductive DivState
  | start | test (e a g : Bool) | back (e q : Bool) | sub (q a c : Bool) | rewind

inductive DivPhase
  | signA (q : Bool) | restA (sx : Bool) | negA (c : Bool) | negA'
  | signB (sx q : Bool) | restB (sx sy : Bool) | negB (sx c : Bool) | negB' (sx : Bool)
  | load (sx sy : Bool) | zero (sx sy : Bool) | back (sx sy : Bool)
  | run (sx sy : Bool) (d : DivState)
  | dropR (sx sy : Bool) | dropO (sx sy : Bool)
  | flip (c : Bool) | keep | emit

def divPass : Routine Alu DivPhase Unit
  | .signA q => (transduce watch q).mount lhsSaved.map
      (Sum.elim (fun q => .inl (.signA q)) (fun s => .inl (.restA s)))
  | .restA sx => (transduce pass ()).mount savedLhs.map
      (Sum.elim (fun _ => .inl (.restA sx))
        (fun _ => .inl (if sx then .negA true else .signB false false)))
  | .negA c => (transduce negStep c).mount lhsSaved.map
      (Sum.elim (fun c => .inl (.negA c)) (fun _ => .inl .negA'))
  | .negA' => (transduce pass ()).mount savedLhs.map
      (Sum.elim (fun _ => .inl .negA') (fun _ => .inl (.signB true false)))
  | .signB sx q => (transduce watch q).mount rhsSaved.map
      (Sum.elim (fun q => .inl (.signB sx q)) (fun s => .inl (.restB sx s)))
  | .restB sx sy => (transduce pass ()).mount savedRhs.map
      (Sum.elim (fun _ => .inl (.restB sx sy))
        (fun _ => .inl (if sy then .negB sx true else .load sx false)))
  | .negB sx c => (transduce negStep c).mount rhsSaved.map
      (Sum.elim (fun c => .inl (.negB sx c)) (fun _ => .inl (.negB' sx)))
  | .negB' sx => (transduce pass ()).mount savedRhs.map
      (Sum.elim (fun _ => .inl (.negB' sx)) (fun _ => .inl (.load sx true)))
  | .load sx sy => (transduce pass ()).mount lhsFactor.map
      (Sum.elim (fun _ => .inl (.load sx sy)) (fun _ => .inl (.zero sx sy)))
  | .zero sx sy => (fork id (fun _ => false) ()).mount rhsZero.map
      (Sum.elim (fun _ => .inl (.zero sx sy)) (fun _ => .inl (.back sx sy)))
  | .back sx sy => (transduce pass ()).mount savedRhs.map
      (Sum.elim (fun _ => .inl (.back sx sy)) (fun _ => .inl (.run sx sy .start)))
  | .run sx sy .start => Div.dispatch (fun e a g => .inl (.run sx sy (.test e a g)))
      (.inl (.dropR sx sy))
  | .run sx sy (.test e a g) => Div.compareCode (fun e a g => .inl (.run sx sy (.test e a g)))
      (fun e q => .inl (.run sx sy (.back e q))) e a g
  | .run sx sy (.back e q) => Mul.restore (.inl (.run sx sy (.back e q)))
      (.inl (.run sx sy (.sub q e q)))
  | .run sx sy (.sub q a c) => Div.subtractCode (fun q a c => .inl (.run sx sy (.sub q a c)))
      (.inl (.run sx sy .rewind)) q a c
  | .run sx sy .rewind => Mul.restore (.inl (.run sx sy .rewind)) (.inl (.run sx sy .start))
  | .dropR sx sy => (transduce discard ()).mount drainRhs.map
      (Sum.elim (fun _ => .inl (.dropR sx sy)) (fun _ => .inl (.dropO sx sy)))
  | .dropO sx sy => (transduce discard ()).mount drainOut.map
      (Sum.elim (fun _ => .inl (.dropO sx sy)) (fun _ => .inl (if sx != sy then .flip true else .keep)))
  | .flip c => (transduce negStep c).mount quoSaved.map
      (Sum.elim (fun c => .inl (.flip c)) (fun _ => .inl .emit))
  | .keep => (transduce pass ()).mount quoSaved.map
      (Sum.elim (fun _ => .inl .keep) (fun _ => .inl .emit))
  | .emit => (transduce pass ()).mount savedOut.map
      (Sum.elim (fun _ => .inl .emit) (fun _ => .inr ()))

/-! ### Arithmetic facts -/

theorem value_enc_nat (W n : ℕ) (h : n < 2^W) : value (enc W n) = n := by
  have e := value_enc W n
  have : ((n : ℤ) % 2^W) = n := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)
  rw [this] at e
  exact_mod_cast e

theorem natAbs_lt {w : ℕ} {x : ℤ} (lo : -2^w ≤ x) (hi : x < 2^w) : x.natAbs ≤ 2^w := by
  have h : ((x.natAbs : ℕ) : ℤ) ≤ (2:ℤ)^w := by
    rcases Int.natAbs_eq x with e|e <;> omega
  exact_mod_cast h

theorem enc_natAbs (W : ℕ) (x : ℤ) :
    enc W (if decide (x < 0) then -x else x) = enc W x.natAbs := by
  congr 1
  have e := Int.natAbs_eq x
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem quotient_sign (x y q : ℤ) (hx : x = q * y) (hy : y ≠ 0) :
    (if (decide (x < 0) != decide (y < 0)) = true then -(q.natAbs : ℤ) else (q.natAbs : ℤ)) =
      q := by
  have e := Int.natAbs_eq q
  generalize q.natAbs = n at e ⊢
  subst hx
  have s1 : y < 0 → q < 0 → 0 < q*y := fun h1 h2 => Int.mul_pos_of_neg_of_neg h2 h1
  have s2 : 0 < y → 0 < q → 0 < q*y := fun h1 h2 => Int.mul_pos h2 h1
  have s3 : y < 0 → 0 < q → q*y < 0 := fun h1 h2 => Int.mul_neg_of_pos_of_neg h2 h1
  have s4 : 0 < y → q < 0 → q*y < 0 := fun h1 h2 => Int.mul_neg_of_neg_of_pos h2 h1
  have s5 : q = 0 → q*y = 0 := fun h => by rw [h,zero_mul]
  split <;> rename_i d
  · rw [bne_iff_ne,ne_eq,decide_eq_decide] at d
    omega
  · rw [bne_iff_ne,ne_eq,decide_eq_decide,not_not] at d
    omega

/-! ### Stage traces -/

theorem stage_lhs (w : ℕ) (x : ℤ) (lo : -2^w ≤ x) (hi : x < 2^w) (r o f t q : List Bool) :
    Trace divPass.prog (some (.inl (.signA false))) (alu (enc (w+1) x) r o f [] t q)
      (some (.inl (.signB (decide (x < 0)) false))) (alu (enc (w+1) x.natAbs) r o f [] t q)
      (if x < 0 then w+2+(w+2)+(w+2+(w+2)) else w+2+(w+2)) := by
  have len := enc_length (w+1) x
  have sgn := sign_enc lo hi
  have a : Trace divPass.prog (some (.inl (.signA false))) (alu (enc (w+1) x) r o f [] t q)
      (some (.inl (.restA (decide (x < 0))))) (alu [] r o f (enc (w+1) x).reverse t q) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := lhsSaved) (r := transduce watch)
      (ι := fun q => .inl (.signA q)) (ε := fun s => .inl (.restA s)) (a := false)
      (e := (enc (w+1) x).getLastD false) (fun _ => rfl) (alu (enc (w+1) x) r o f [] t q)
      (S₀ := alu (enc (w+1) x) r o f [] t q) (S₁ := alu [] r o f (enc (w+1) x).reverse t q)
      (by simp) (by simp) (watch_trace false (enc (w+1) x) [])
    rwa [sgn,len] at m
  have b : Trace divPass.prog (some (.inl (.restA (decide (x < 0)))))
      (alu [] r o f (enc (w+1) x).reverse t q)
      (some (.inl (if decide (x < 0) then .negA true else .signB false false)))
      (alu (enc (w+1) x) r o f [] t q) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := savedLhs) (r := transduce pass)
      (ι := fun _ => .inl (.restA (decide (x < 0))))
      (ε := fun _ => .inl (if decide (x < 0) then .negA true else .signB false false))
      (a := ()) (e := ()) (fun _ => rfl) (alu [] r o f (enc (w+1) x).reverse t q)
      (S₀ := alu [] r o f (enc (w+1) x).reverse t q) (S₁ := alu (enc (w+1) x) r o f [] t q)
      (by simp) (by simp) (move_trace (enc (w+1) x).reverse [])
    rwa [List.length_reverse,len] at m
  by_cases neg : x < 0
  · have c : Trace divPass.prog (some (.inl (.negA true))) (alu (enc (w+1) x) r o f [] t q)
        (some (.inl .negA')) (alu [] r o f (enc (w+1) (-x)).reverse t q) (w+2) := by
      have m := mount_at (p := divPass.prog) (ρ := lhsSaved) (r := transduce negStep)
        (ι := fun c => .inl (.negA c)) (ε := fun _ => .inl .negA') (a := true)
        (e := (runMap negStep true (enc (w+1) x)).1) (fun _ => rfl)
        (alu (enc (w+1) x) r o f [] t q) (S₀ := alu (enc (w+1) x) r o f [] t q)
        (S₁ := alu [] r o f (enc (w+1) (-x)).reverse t q) (by simp) (by simp [neg_enc])
        (transduce_trace negStep true (enc (w+1) x) [])
      rwa [len] at m
    have d : Trace divPass.prog (some (.inl .negA')) (alu [] r o f (enc (w+1) (-x)).reverse t q)
        (some (.inl (.signB true false))) (alu (enc (w+1) (-x)) r o f [] t q) (w+2) := by
      have m := mount_at (p := divPass.prog) (ρ := savedLhs) (r := transduce pass)
        (ι := fun _ => .inl .negA') (ε := fun _ => .inl (.signB true false))
        (a := ()) (e := ()) (fun _ => rfl) (alu [] r o f (enc (w+1) (-x)).reverse t q)
        (S₀ := alu [] r o f (enc (w+1) (-x)).reverse t q)
        (S₁ := alu (enc (w+1) (-x)) r o f [] t q)
        (by simp) (by simp) (move_trace (enc (w+1) (-x)).reverse [])
      rwa [List.length_reverse,enc_length] at m
    have e := enc_natAbs (w+1) x
    simp only [neg,decide_true,↓reduceIte] at e a b ⊢
    rw [← e]
    exact (a.append b).append (c.append d)
  · have e := enc_natAbs (w+1) x
    simp only [neg,decide_false,Bool.false_eq_true,↓reduceIte] at e a b ⊢
    rw [← e]
    exact a.append b

theorem stage_rhs (w : ℕ) (sx : Bool) (y : ℤ) (lo : -2^w ≤ y) (hi : y < 2^w)
    (l o f t q : List Bool) :
    Trace divPass.prog (some (.inl (.signB sx false))) (alu l (enc (w+1) y) o f [] t q)
      (some (.inl (.load sx (decide (y < 0))))) (alu l (enc (w+1) y.natAbs) o f [] t q)
      (if y < 0 then w+2+(w+2)+(w+2+(w+2)) else w+2+(w+2)) := by
  have len := enc_length (w+1) y
  have sgn := sign_enc lo hi
  have a : Trace divPass.prog (some (.inl (.signB sx false))) (alu l (enc (w+1) y) o f [] t q)
      (some (.inl (.restB sx (decide (y < 0))))) (alu l [] o f (enc (w+1) y).reverse t q)
      (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := rhsSaved) (r := transduce watch)
      (ι := fun q => .inl (.signB sx q)) (ε := fun s => .inl (.restB sx s)) (a := false)
      (e := (enc (w+1) y).getLastD false) (fun _ => rfl) (alu l (enc (w+1) y) o f [] t q)
      (S₀ := alu l (enc (w+1) y) o f [] t q) (S₁ := alu l [] o f (enc (w+1) y).reverse t q)
      (by simp) (by simp) (watch_trace false (enc (w+1) y) [])
    rwa [sgn,len] at m
  have b : Trace divPass.prog (some (.inl (.restB sx (decide (y < 0)))))
      (alu l [] o f (enc (w+1) y).reverse t q)
      (some (.inl (if decide (y < 0) then .negB sx true else .load sx false)))
      (alu l (enc (w+1) y) o f [] t q) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := savedRhs) (r := transduce pass)
      (ι := fun _ => .inl (.restB sx (decide (y < 0))))
      (ε := fun _ => .inl (if decide (y < 0) then .negB sx true else .load sx false))
      (a := ()) (e := ()) (fun _ => rfl) (alu l [] o f (enc (w+1) y).reverse t q)
      (S₀ := alu l [] o f (enc (w+1) y).reverse t q) (S₁ := alu l (enc (w+1) y) o f [] t q)
      (by simp) (by simp) (move_trace (enc (w+1) y).reverse [])
    rwa [List.length_reverse,len] at m
  by_cases neg : y < 0
  · have c : Trace divPass.prog (some (.inl (.negB sx true))) (alu l (enc (w+1) y) o f [] t q)
        (some (.inl (.negB' sx))) (alu l [] o f (enc (w+1) (-y)).reverse t q) (w+2) := by
      have m := mount_at (p := divPass.prog) (ρ := rhsSaved) (r := transduce negStep)
        (ι := fun c => .inl (.negB sx c)) (ε := fun _ => .inl (.negB' sx)) (a := true)
        (e := (runMap negStep true (enc (w+1) y)).1) (fun _ => rfl)
        (alu l (enc (w+1) y) o f [] t q) (S₀ := alu l (enc (w+1) y) o f [] t q)
        (S₁ := alu l [] o f (enc (w+1) (-y)).reverse t q) (by simp) (by simp [neg_enc])
        (transduce_trace negStep true (enc (w+1) y) [])
      rwa [len] at m
    have d : Trace divPass.prog (some (.inl (.negB' sx)))
        (alu l [] o f (enc (w+1) (-y)).reverse t q)
        (some (.inl (.load sx true))) (alu l (enc (w+1) (-y)) o f [] t q) (w+2) := by
      have m := mount_at (p := divPass.prog) (ρ := savedRhs) (r := transduce pass)
        (ι := fun _ => .inl (.negB' sx)) (ε := fun _ => .inl (.load sx true))
        (a := ()) (e := ()) (fun _ => rfl) (alu l [] o f (enc (w+1) (-y)).reverse t q)
        (S₀ := alu l [] o f (enc (w+1) (-y)).reverse t q)
        (S₁ := alu l (enc (w+1) (-y)) o f [] t q)
        (by simp) (by simp) (move_trace (enc (w+1) (-y)).reverse [])
      rwa [List.length_reverse,enc_length] at m
    have e := enc_natAbs (w+1) y
    simp only [neg,decide_true,↓reduceIte] at e a b ⊢
    rw [← e]
    exact (a.append b).append (c.append d)
  · have e := enc_natAbs (w+1) y
    simp only [neg,decide_false,Bool.false_eq_true,↓reduceIte] at e a b ⊢
    rw [← e]
    exact a.append b

theorem linked (sx sy : Bool) :
    Div.Linked divPass.prog (.inl (.run sx sy .start)) (fun e a g => .inl (.run sx sy (.test e a g)))
      (fun e q => .inl (.run sx sy (.back e q))) (fun q a c => .inl (.run sx sy (.sub q a c)))
      (.inl (.run sx sy .rewind)) (.inl (.dropR sx sy)) :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩

/-- Unsigned division of the magnitudes, leaving the quotient word. -/
theorem stage_divide (w : ℕ) (sx sy : Bool) (X Y : ℕ) (hX : X < 2^(w+1))
    (pos : 0 < Y) (hY : Y ≤ 2^w) :
    Trace divPass.prog (some (.inl (.load sx sy))) (alu (enc (w+1) X) (enc (w+1) Y) [] [] [] [] [])
      (some (.inl (if sx != sy then .flip true else .keep)))
      (alu [] [] [] [] [] [] (enc (w+1) (X / Y : ℕ)))
      (w+2+(w+2+(Div.ticks (w+1) (w+1)+(w+2+(w+2+(w+2)))))) := by
  set A := enc (w+1) X
  set B := enc (w+1) Y
  have la : A.length = w+1 := enc_length _ _
  have lb : B.length = w+1 := enc_length _ _
  have vb : value B = Y := value_enc_nat _ _ (by
    have : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega)
  have va : value A = X := value_enc_nat _ _ hX
  have s1 : Trace divPass.prog (some (.inl (.load sx sy))) (alu A B [] [] [] [] [])
      (some (.inl (.zero sx sy))) (alu [] B [] A.reverse [] [] []) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := lhsFactor) (r := transduce pass)
      (ι := fun _ => .inl (.load sx sy)) (ε := fun _ => .inl (.zero sx sy)) (a := ()) (e := ())
      (fun _ => rfl) (alu A B [] [] [] [] []) (S₀ := alu A B [] [] [] [] [])
      (S₁ := alu [] B [] A.reverse [] [] []) (by simp) (by simp) (move_trace A [])
    rwa [la] at m
  have s2 : Trace divPass.prog (some (.inl (.zero sx sy))) (alu [] B [] A.reverse [] [] [])
      (some (.inl (.back sx sy))) (alu [] [] (Div.zeroes B) A.reverse B.reverse [] []) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := rhsZero) (r := fork id (fun _ => false))
      (ι := fun _ => .inl (.zero sx sy)) (ε := fun _ => .inl (.back sx sy)) (a := ()) (e := ())
      (fun _ => rfl) (alu [] B [] A.reverse [] [] []) (S₀ := alu [] B [] A.reverse [] [] [])
      (S₁ := alu [] [] (Div.zeroes B) A.reverse B.reverse [] [])
      (by simp) (by simp [Div.zeroes]) (fork_trace id (fun _ => false) B [] [])
    rwa [lb] at m
  have s3 : Trace divPass.prog (some (.inl (.back sx sy)))
      (alu [] [] (Div.zeroes B) A.reverse B.reverse [] [])
      (some (.inl (.run sx sy .start))) (alu [] B (Div.zeroes B) A.reverse [] [] []) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := savedRhs) (r := transduce pass)
      (ι := fun _ => .inl (.back sx sy)) (ε := fun _ => .inl (.run sx sy .start))
      (a := ()) (e := ()) (fun _ => rfl) (alu [] [] (Div.zeroes B) A.reverse B.reverse [] [])
      (S₀ := alu [] [] (Div.zeroes B) A.reverse B.reverse [] [])
      (S₁ := alu [] B (Div.zeroes B) A.reverse [] [] []) (by simp) (by simp)
      (move_trace B.reverse [])
    rwa [List.length_reverse,lb] at m
  have fit : 2*value B ≤ 2^B.length := by
    rw [vb,lb,pow_succ]
    omega
  have bpos : 0 < value B := by rw [vb]; exact pos
  obtain ⟨ql,rl,rlt,_⟩ := Div.divide_spec A.reverse B (Div.zeroes B) []
    (by simp [Div.zeroes]) (by simpa [Div.zeroes,zero_word] using bpos) fit
  obtain ⟨qv,_⟩ := Div.divide_exact A.reverse B bpos fit
  set ans := Div.divide A.reverse B (Div.zeroes B) []
  have s4 : Trace divPass.prog (some (.inl (.run sx sy .start)))
      (alu [] B (Div.zeroes B) A.reverse [] [] [])
      (some (.inl (.dropR sx sy))) (alu [] B ans.2 [] [] [] ans.1) (Div.ticks (w+1) (w+1)) := by
    have m := Div.divide_trace (fun _ => []) divPass.prog _ _ _ _ _ _ (linked sx sy)
      A.reverse B (Div.zeroes B) [] (by simp [Div.zeroes])
      (by simpa [Div.zeroes,zero_word] using bpos) fit
    rw [List.length_reverse,la,lb] at m
    exact m
  have lq : ans.1.length = w+1 := by
    rw [ql]
    simp [la]
  have lr : ans.2.length = w+1 := by rw [rl,lb]
  have s5 : Trace divPass.prog (some (.inl (.dropR sx sy))) (alu [] B ans.2 [] [] [] ans.1)
      (some (.inl (.dropO sx sy))) (alu [] [] ans.2 [] [] [] ans.1) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := drainRhs) (r := transduce discard)
      (ι := fun _ => .inl (.dropR sx sy)) (ε := fun _ => .inl (.dropO sx sy)) (a := ()) (e := ())
      (fun _ => rfl) (alu [] B ans.2 [] [] [] ans.1) (S₀ := alu [] B ans.2 [] [] [] ans.1)
      (S₁ := alu [] [] ans.2 [] [] [] ans.1) (by simp) (by simp) (drain_trace B [])
    rwa [lb] at m
  have s6 : Trace divPass.prog (some (.inl (.dropO sx sy))) (alu [] [] ans.2 [] [] [] ans.1)
      (some (.inl (if sx != sy then .flip true else .keep))) (alu [] [] [] [] [] [] ans.1)
      (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := drainOut) (r := transduce discard)
      (ι := fun _ => .inl (.dropO sx sy))
      (ε := fun _ => .inl (if sx != sy then .flip true else .keep)) (a := ()) (e := ())
      (fun _ => rfl) (alu [] [] ans.2 [] [] [] ans.1) (S₀ := alu [] [] ans.2 [] [] [] ans.1)
      (S₁ := alu [] [] [] [] [] [] ans.1) (by simp) (by simp) (drain_trace ans.2 [])
    rwa [lr] at m
  have word : ans.1 = enc (w+1) (X / Y : ℕ) := by
    apply enc_of_mod lq
    rw [qv,List.reverse_reverse,va,vb]
  rw [← word]
  exact ((((s1.append s2).append s3).append s4).append s5).append s6

/-- Apply the sign and return the quotient on the output stack. -/
theorem stage_sign (w : ℕ) (flip : Bool) (z : ℤ) :
    Trace divPass.prog (some (.inl (if flip then .flip true else .keep)))
      (alu [] [] [] [] [] [] (enc (w+1) z))
      (some (.inr ())) (alu [] [] (enc (w+1) (if flip then -z else z)) [] [] [] [])
      (w+2+(w+2)) := by
  have emit (v : List Bool) (hv : v.length = w+1) :
      Trace divPass.prog (some (.inl .emit)) (alu [] [] [] [] v.reverse [] [])
        (some (.inr ())) (alu [] [] v [] [] [] []) (w+2) := by
    have m := mount_at (p := divPass.prog) (ρ := savedOut) (r := transduce pass)
      (ι := fun _ => .inl .emit) (ε := fun _ => .inr ()) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] [] [] [] v.reverse [] []) (S₀ := alu [] [] [] [] v.reverse [] [])
      (S₁ := alu [] [] v [] [] [] []) (by simp) (by simp) (move_trace v.reverse [])
    rwa [List.length_reverse,hv] at m
  cases flip with
  | true =>
    have m := mount_at (p := divPass.prog) (ρ := quoSaved) (r := transduce negStep)
      (ι := fun c => .inl (.flip c)) (ε := fun _ => .inl .emit) (a := true)
      (e := (runMap negStep true (enc (w+1) z)).1) (fun _ => rfl)
      (alu [] [] [] [] [] [] (enc (w+1) z)) (S₀ := alu [] [] [] [] [] [] (enc (w+1) z))
      (S₁ := alu [] [] [] [] (enc (w+1) (-z)).reverse [] []) (by simp) (by simp [neg_enc])
      (transduce_trace negStep true (enc (w+1) z) [])
    rw [enc_length] at m
    exact m.append (emit _ (enc_length _ _))
  | false =>
    have m := mount_at (p := divPass.prog) (ρ := quoSaved) (r := transduce pass)
      (ι := fun _ => .inl .keep) (ε := fun _ => .inl .emit) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] [] [] [] [] [] (enc (w+1) z)) (S₀ := alu [] [] [] [] [] [] (enc (w+1) z))
      (S₁ := alu [] [] [] [] (enc (w+1) z).reverse [] []) (by simp) (by simp)
      (move_trace (enc (w+1) z) [])
    rw [enc_length] at m
    exact m.append (emit _ (enc_length _ _))

def divCost (w : ℕ) (sx sy : Bool) : ℕ :=
  (if sx then 4*(w+2) else 2*(w+2)) + (if sy then 4*(w+2) else 2*(w+2)) +
    7*(w+2) + Div.ticks (w+1) (w+1)

theorem divCost_le (w : ℕ) (sx sy : Bool) : divCost w sx sy ≤ 15*(w+2) + Div.ticks (w+1) (w+1) := by
  unfold divCost
  cases sx <;> cases sy <;> simp <;> omega

/-- Exact signed division: for `x = q*y` with `y ≠ 0` and both operands in the
signed range of width `w+1`, the routine returns the encoding of `q`. -/
theorem div_trace (w : ℕ) (x y q : ℤ) (hx : x = q * y) (hy : y ≠ 0)
    (xlo : -2^w ≤ x) (xhi : x < 2^w) (ylo : -2^w ≤ y) (yhi : y < 2^w) :
    Trace divPass.prog (some (.inl (.signA false)))
      (alu (enc (w+1) x) (enc (w+1) y) [] [] [] [] [])
      (some (.inr ())) (alu [] [] (enc (w+1) q) [] [] [] [])
      (divCost w (decide (x < 0)) (decide (y < 0))) := by
  have a := stage_lhs w x xlo xhi (enc (w+1) y) [] [] [] []
  have b := stage_rhs w (decide (x < 0)) y ylo yhi (enc (w+1) x.natAbs) [] [] [] []
  have small : x.natAbs < 2^(w+1) := by
    have := natAbs_lt xlo xhi
    have : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have ypos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have c := stage_divide w (decide (x < 0)) (decide (y < 0)) x.natAbs y.natAbs small ypos
    (natAbs_lt ylo yhi)
  have quot : x.natAbs / y.natAbs = q.natAbs := by
    rw [hx,Int.natAbs_mul,Nat.mul_div_cancel _ ypos]
  rw [quot] at c
  have d := stage_sign w (decide (x < 0) != decide (y < 0)) q.natAbs
  have e : (if (decide (x < 0) != decide (y < 0)) = true then -(q.natAbs : ℤ) else (q.natAbs : ℤ)) =
      q := quotient_sign x y q hx hy
  have d' : Trace divPass.prog
      (some (.inl (if (decide (x < 0) != decide (y < 0)) then .flip true else .keep)))
      (alu [] [] [] [] [] [] (enc (w+1) (q.natAbs : ℕ)))
      (some (.inr ())) (alu [] [] (enc (w+1) q) [] [] [] []) (w+2+(w+2)) := by
    rwa [e] at d
  have h := ((a.append b).append c).append d'
  have cost : w+2+(w+2)+(w+2+(w+2+(Div.ticks (w+1) (w+1)+(w+2+(w+2+(w+2)))))+
      ((if y < 0 then w+2+(w+2)+(w+2+(w+2)) else w+2+(w+2))+
        (if x < 0 then w+2+(w+2)+(w+2+(w+2)) else w+2+(w+2)))) =
      divCost w (decide (x < 0)) (decide (y < 0)) := by
    unfold divCost
    by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0 <;> simp [hx0,hy0] <;> omega
  rw [cost] at h
  exact h

end HasseCounting.Stack.Routines
