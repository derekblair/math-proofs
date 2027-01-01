import HasseTwos
import HasseTimesTrace
import HasseDivideTrace

/-! A signed arithmetic unit on seven Boolean stacks. All operands are
two's complement words of one width, least significant bit on top. Each
arithmetic operation consumes its operands, leaves the encoding of the
exact integer result on the output stack and empties all scratch stacks.
The sign test restores its operand and exits on the sign. The register
file is the one used by the multiplication and division passes. -/
namespace HasseCounting.Stack.Routines
open HasseCounting.Stack

/-! ### Injective placements of two and three stacks -/

section Place
variable {K : Type} [DecidableEq K]

def onTwo (i j : K) (h : i ≠ j) : Rename Two K where
  map k := match k with
    | .src => i
    | .dst => j
  inv k := if k = i then some .src else if k = j then some .dst else none
  inv_map k := by cases k <;> simp [h.symm]
  map_inv {k' k} e := by
    by_cases h1 : k' = i
    · subst h1
      simp only [ite_true] at e
      cases e
      rfl
    · by_cases h2 : k' = j
      · subst h2
        simp only [h1,ite_false,ite_true] at e
        cases e
        rfl
      · simp [h1,h2] at e

theorem embed_onTwo (i j : K) (h : i ≠ j) (S : Store K) (x y : List Bool) :
    (onTwo i j h).embed S (two x y) = Function.update (Function.update S i x) j y := by
  funext k
  unfold Rename.embed
  by_cases h1 : k = i
  · subst h1
    simp [onTwo,h]
  · by_cases h2 : k = j
    · subst h2
      simp [onTwo,h1]
    · simp [onTwo,h1,h2]

def onThree (i j k : K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Rename Three K where
  map t := match t with
    | .x => i
    | .y => j
    | .z => k
  inv t := if t = i then some .x else if t = j then some .y else if t = k then some .z else none
  inv_map t := by cases t <;> simp [hij.symm,hik.symm,hjk.symm]
  map_inv {t u} e := by
    by_cases h1 : t = i
    · subst h1
      simp only [ite_true] at e
      cases e
      rfl
    · by_cases h2 : t = j
      · subst h2
        simp only [h1,ite_false,ite_true] at e
        cases e
        rfl
      · by_cases h3 : t = k
        · subst h3
          simp only [h1,h2,ite_false,ite_true] at e
          cases e
          rfl
        · simp [h1,h2,h3] at e

theorem embed_onThree (i j k : K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (S : Store K) (a b c : List Bool) :
    (onThree i j k hij hik hjk).embed S (three a b c) =
      Function.update (Function.update (Function.update S i a) j b) k c := by
  funext t
  unfold Rename.embed
  by_cases h1 : t = i
  · subst h1
    simp [onThree,hij,hik]
  · by_cases h2 : t = j
    · subst h2
      simp [onThree,h1,hjk]
    · by_cases h3 : t = k
      · subst h3
        simp [onThree,h1,h2]
      · simp [onThree,h1,h2,h3]

end Place

/-! ### The register file -/

/-- Seven stacks: the multiplication wires, the quotient and one more input. -/
abbrev Alu := Div.Reg Unit

/-- Named positions of the register file. -/
abbrev lhs : Alu := .other (some ())
abbrev rhs : Alu := .operand
abbrev out : Alu := .acc
abbrev quo : Alu := .other none

def alu (l r o f s t q : List Bool) : Store Alu :=
  Mul.mem (Div.data (fun _ => l) q) f r o s t

section Updates
variable (l r o f s t q v : List Bool)

@[simp] theorem alu_lhs : alu l r o f s t q lhs = l := rfl
@[simp] theorem alu_rhs : alu l r o f s t q .operand = r := rfl
@[simp] theorem alu_out : alu l r o f s t q .acc = o := rfl
@[simp] theorem alu_factor : alu l r o f s t q .factor = f := rfl
@[simp] theorem alu_saved : alu l r o f s t q .saved = s := rfl
@[simp] theorem alu_result : alu l r o f s t q .result = t := rfl
@[simp] theorem alu_quo : alu l r o f s t q quo = q := rfl

@[simp] theorem set_lhs : Function.update (alu l r o f s t q) lhs v = alu v r o f s t q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_rhs : Function.update (alu l r o f s t q) .operand v = alu l v o f s t q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_out : Function.update (alu l r o f s t q) .acc v = alu l r v f s t q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_factor :
    Function.update (alu l r o f s t q) .factor v = alu l r o v s t q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_saved :
    Function.update (alu l r o f s t q) .saved v = alu l r o f v t q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_result :
    Function.update (alu l r o f s t q) .result v = alu l r o f s v q := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

@[simp] theorem set_quo : Function.update (alu l r o f s t q) quo v = alu l r o f s t v := by
  funext k
  rcases k with _|_|_|_|_|(_|_) <;> simp [Function.update,alu,Mul.mem,Div.data]

end Updates

theorem alu_mem (l r o f s t q : List Bool) :
    alu l r o f s t q = Mul.mem (Div.data (fun _ => l) q) f r o s t := rfl

/-! ### Placements used by the operations -/

def zipIn : Rename Three Alu := onThree lhs rhs .saved (by decide) (by decide) (by decide)
def savedOut : Rename Two Alu := onTwo .saved .acc (by decide)
def lhsSaved : Rename Two Alu := onTwo lhs .saved (by decide)
def savedLhs : Rename Two Alu := onTwo .saved lhs (by decide)
def lhsFactor : Rename Two Alu := onTwo lhs .factor (by decide)
def rhsZero : Rename Three Alu := onThree rhs .saved .acc (by decide) (by decide) (by decide)
def savedRhs : Rename Two Alu := onTwo .saved rhs (by decide)
def rhsSaved : Rename Two Alu := onTwo rhs .saved (by decide)
def drainRhs : Rename Two Alu := onTwo rhs .result (by decide)
def drainOut : Rename Two Alu := onTwo .acc .result (by decide)
def quoSaved : Rename Two Alu := onTwo quo .saved (by decide)
def factorAt : Rename Two Alu := onTwo .saved .factor (by decide)

section Embeds
variable (l r o f s t q a b c : List Bool)

@[simp] theorem at_zipIn : zipIn.embed (alu l r o f s t q) (three a b c) = alu a b o f c t q := by
  simp [zipIn,embed_onThree]

@[simp] theorem at_savedOut : savedOut.embed (alu l r o f s t q) (two a b) = alu l r b f a t q := by
  simp [savedOut,embed_onTwo]

@[simp] theorem at_lhsSaved : lhsSaved.embed (alu l r o f s t q) (two a b) = alu a r o f b t q := by
  simp [lhsSaved,embed_onTwo]

@[simp] theorem at_savedLhs : savedLhs.embed (alu l r o f s t q) (two a b) = alu b r o f a t q := by
  simp [savedLhs,embed_onTwo]

@[simp] theorem at_lhsFactor :
    lhsFactor.embed (alu l r o f s t q) (two a b) = alu a r o b s t q := by
  simp [lhsFactor,embed_onTwo]

@[simp] theorem at_rhsZero :
    rhsZero.embed (alu l r o f s t q) (three a b c) = alu l a c f b t q := by
  simp [rhsZero,embed_onThree]

@[simp] theorem at_savedRhs : savedRhs.embed (alu l r o f s t q) (two a b) = alu l b o f a t q := by
  simp [savedRhs,embed_onTwo]

@[simp] theorem at_rhsSaved : rhsSaved.embed (alu l r o f s t q) (two a b) = alu l a o f b t q := by
  simp [rhsSaved,embed_onTwo]

@[simp] theorem at_drainRhs : drainRhs.embed (alu l r o f s t q) (two a b) = alu l a o f s b q := by
  simp [drainRhs,embed_onTwo]

@[simp] theorem at_drainOut : drainOut.embed (alu l r o f s t q) (two a b) = alu l r a f s b q := by
  simp [drainOut,embed_onTwo]

@[simp] theorem at_quoSaved : quoSaved.embed (alu l r o f s t q) (two a b) = alu l r o f b t a := by
  simp [quoSaved,embed_onTwo]

@[simp] theorem at_factorAt : factorAt.embed (alu l r o f s t q) (two a b) = alu l r o b a t q := by
  simp [factorAt,embed_onTwo]

end Embeds

/-- Transport a routine trace into a register-file program and rewrite both stores. -/
theorem mount_at {S E L : Type} {K : Type} [DecidableEq K] {p : Program Alu L}
    {ρ : Rename K Alu} {r : Routine K S E} {ι : S → L} {ε : E → L}
    (hm : Mounted p ρ r ι ε) (rest : Store Alu) {a : S} {e : E} {s t : Store K} {n : ℕ}
    {S₀ S₁ : Store Alu} (h₀ : ρ.embed rest s = S₀) (h₁ : ρ.embed rest t = S₁)
    (h : Trace r.prog (some (.inl a)) s (some (.inr e)) t n) :
    Trace p (some (ι a)) S₀ (some (ε e)) S₁ n := by
  rw [← h₀,← h₁]
  exact h.mount hm rest

/-! ### Addition, subtraction, negation and sign -/

inductive RippleState
  | run (c : Bool) | back

/-- Ripple over both inputs into scratch, then reverse into the output. -/
def ripplePass (g : Bool → Bool) : Routine Alu RippleState Unit
  | .run c => (zip (ripple g) c).mount zipIn.map
      (Sum.elim (fun c => .inl (.run c)) (fun _ => .inl .back))
  | .back => (transduce pass ()).mount savedOut.map
      (Sum.elim (fun _ => .inl .back) (fun _ => .inr ()))

theorem ripple_trace (g : Bool → Bool) (c : Bool) (x y f t q : List Bool)
    (h : x.length = y.length) :
    Trace (ripplePass g).prog (some (.inl (.run c))) (alu x y [] f [] t q)
      (some (.inr ())) (alu [] [] (runZip (ripple g) c x y).2 f [] t q)
      (x.length+1+(x.length+1)) := by
  have l : (runZip (ripple g) c x y).2.length = x.length := (runZip_ripple g c x y h).1
  have a : Trace (ripplePass g).prog (some (.inl (.run c))) (alu x y [] f [] t q)
      (some (.inl .back)) (alu [] [] [] f (runZip (ripple g) c x y).2.reverse t q) (x.length+1) :=
    mount_at (p := (ripplePass g).prog) (ρ := zipIn) (r := zip (ripple g))
      (ι := fun c => .inl (.run c)) (ε := fun _ => .inl .back) (a := c)
      (e := (runZip (ripple g) c x y).1) (fun _ => rfl) (alu x y [] f [] t q)
      (by simp) (by simp) (zip_trace (ripple g) c x y [] h)
  have b : Trace (ripplePass g).prog (some (.inl .back))
      (alu [] [] [] f (runZip (ripple g) c x y).2.reverse t q)
      (some (.inr ())) (alu [] [] (runZip (ripple g) c x y).2 f [] t q) (x.length+1) := by
    have m := mount_at (p := (ripplePass g).prog) (ρ := savedOut) (r := transduce pass)
      (ι := fun _ => .inl .back) (ε := fun _ => .inr ()) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] [] [] f (runZip (ripple g) c x y).2.reverse t q)
      (S₀ := alu [] [] [] f (runZip (ripple g) c x y).2.reverse t q)
      (S₁ := alu [] [] (runZip (ripple g) c x y).2 f [] t q) (by simp) (by simp)
      (move_trace (runZip (ripple g) c x y).2.reverse [])
    rwa [List.length_reverse,l] at m
  exact a.append b

theorem add_trace (w : ℕ) (a b : ℤ) (f t q : List Bool) :
    Trace (ripplePass id).prog (some (.inl (.run false))) (alu (enc w a) (enc w b) [] f [] t q)
      (some (.inr ())) (alu [] [] (enc w (a+b)) f [] t q) (2*w+2) := by
  have h := ripple_trace id false (enc w a) (enc w b) f t q (by simp [enc_length])
  rw [add_enc,enc_length,show w+1+(w+1) = 2*w+2 by omega] at h
  exact h

theorem sub_trace (w : ℕ) (a b : ℤ) (f t q : List Bool) :
    Trace (ripplePass (!·)).prog (some (.inl (.run true))) (alu (enc w a) (enc w b) [] f [] t q)
      (some (.inr ())) (alu [] [] (enc w (a-b)) f [] t q) (2*w+2) := by
  have h := ripple_trace (!·) true (enc w a) (enc w b) f t q (by simp [enc_length])
  rw [sub_enc,enc_length,show w+1+(w+1) = 2*w+2 by omega] at h
  exact h

/-- Negate the left input into the output. -/
def negPass : Routine Alu RippleState Unit
  | .run c => (transduce negStep c).mount lhsSaved.map
      (Sum.elim (fun c => .inl (.run c)) (fun _ => .inl .back))
  | .back => (transduce pass ()).mount savedOut.map
      (Sum.elim (fun _ => .inl .back) (fun _ => .inr ()))

theorem neg_trace (w : ℕ) (a : ℤ) (r f t q : List Bool) :
    Trace negPass.prog (some (.inl (.run true))) (alu (enc w a) r [] f [] t q)
      (some (.inr ())) (alu [] r (enc w (-a)) f [] t q) (2*w+2) := by
  have l : (runMap negStep true (enc w a)).2.length = w := by
    rw [neg_enc,enc_length]
  have x : Trace negPass.prog (some (.inl (.run true))) (alu (enc w a) r [] f [] t q)
      (some (.inl .back)) (alu [] r [] f (enc w (-a)).reverse t q) (w+1) := by
    have m := mount_at (p := negPass.prog) (ρ := lhsSaved) (r := transduce negStep)
      (ι := fun c => .inl (.run c)) (ε := fun _ => .inl .back) (a := true)
      (e := (runMap negStep true (enc w a)).1) (fun _ => rfl)
      (alu (enc w a) r [] f [] t q) (S₀ := alu (enc w a) r [] f [] t q)
      (S₁ := alu [] r [] f (enc w (-a)).reverse t q) (by simp) (by simp [neg_enc])
      (transduce_trace negStep true (enc w a) [])
    rwa [enc_length] at m
  have y : Trace negPass.prog (some (.inl .back)) (alu [] r [] f (enc w (-a)).reverse t q)
      (some (.inr ())) (alu [] r (enc w (-a)) f [] t q) (w+1) := by
    have m := mount_at (p := negPass.prog) (ρ := savedOut) (r := transduce pass)
      (ι := fun _ => .inl .back) (ε := fun _ => .inr ()) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] r [] f (enc w (-a)).reverse t q) (S₀ := alu [] r [] f (enc w (-a)).reverse t q)
      (S₁ := alu [] r (enc w (-a)) f [] t q) (by simp) (by simp)
      (move_trace (enc w (-a)).reverse [])
    rwa [List.length_reverse,enc_length] at m
  have h := x.append y
  rwa [show w+1+(w+1) = 2*w+2 by omega] at h

inductive SignState
  | look (q : Bool) | back (sign : Bool)

/-- Read the sign of the left input and restore it. The exit is the sign. -/
def signPass : Routine Alu SignState Bool
  | .look q => (transduce watch q).mount lhsSaved.map
      (Sum.elim (fun q => .inl (.look q)) (fun s => .inl (.back s)))
  | .back s => (transduce pass ()).mount savedLhs.map
      (Sum.elim (fun _ => .inl (.back s)) (fun _ => .inr s))

theorem sign_trace (x r o f t q : List Bool) :
    Trace signPass.prog (some (.inl (.look false))) (alu x r o f [] t q)
      (some (.inr (x.getLastD false))) (alu x r o f [] t q) (x.length+1+(x.length+1)) := by
  have a : Trace signPass.prog (some (.inl (.look false))) (alu x r o f [] t q)
      (some (.inl (.back (x.getLastD false)))) (alu [] r o f x.reverse t q) (x.length+1) :=
    mount_at (p := signPass.prog) (ρ := lhsSaved) (r := transduce watch)
      (ι := fun q => .inl (.look q)) (ε := fun s => .inl (.back s)) (a := false)
      (e := x.getLastD false) (fun _ => rfl) (alu x r o f [] t q)
      (by simp) (by simp) (watch_trace false x [])
  have b : Trace signPass.prog (some (.inl (.back (x.getLastD false))))
      (alu [] r o f x.reverse t q) (some (.inr (x.getLastD false))) (alu x r o f [] t q)
      (x.length+1) := by
    have m := mount_at (p := signPass.prog) (ρ := savedLhs) (r := transduce pass)
      (ι := fun _ => .inl (.back (x.getLastD false))) (ε := fun _ => .inr (x.getLastD false))
      (a := ()) (e := ()) (fun _ => rfl)
      (alu [] r o f x.reverse t q) (S₀ := alu [] r o f x.reverse t q)
      (S₁ := alu x r o f [] t q) (by simp) (by simp) (move_trace x.reverse [])
    rwa [List.length_reverse] at m
  exact a.append b

theorem sign_enc_trace (w : ℕ) (a : ℤ) (lo : -2^w ≤ a) (hi : a < 2^w) (r o f t q : List Bool) :
    Trace signPass.prog (some (.inl (.look false))) (alu (enc (w+1) a) r o f [] t q)
      (some (.inr (decide (a < 0)))) (alu (enc (w+1) a) r o f [] t q) (2*w+4) := by
  have h := sign_trace (enc (w+1) a) r o f t q
  rw [sign_enc lo hi,enc_length,show w+1+1+(w+1+1) = 2*w+4 by omega] at h
  exact h

/-! ### Multiplication -/

inductive MulState
  | start | feed (e a c : Bool) | rewind

inductive MulPhase
  | load | zero | back | run (m : MulState) | clean

/-- Load the multiplier most significant bit first, zero the accumulator,
run the multiplication pass and discard the multiplicand. -/
def mulPass : Routine Alu MulPhase Unit
  | .load => (transduce pass ()).mount lhsFactor.map
      (Sum.elim (fun _ => .inl .load) (fun _ => .inl .zero))
  | .zero => (fork id (fun _ => false) ()).mount rhsZero.map
      (Sum.elim (fun _ => .inl .zero) (fun _ => .inl .back))
  | .back => (transduce pass ()).mount savedRhs.map
      (Sum.elim (fun _ => .inl .back) (fun _ => .inl (.run .start)))
  | .run .start => Mul.next (fun e a c => .inl (.run (.feed e a c))) (.inl .clean)
  | .run (.feed e a c) =>
      Mul.column (fun e a c => .inl (.run (.feed e a c))) (.inl (.run .rewind)) e a c
  | .run .rewind => Mul.restore (.inl (.run .rewind)) (.inl (.run .start))
  | .clean => (transduce discard ()).mount drainRhs.map
      (Sum.elim (fun _ => .inl .clean) (fun _ => .inr ()))

def mulCost (w : ℕ) := 4*(w+1) + Mul.ticks w w

theorem mul_trace (w : ℕ) (a b : ℤ) :
    Trace mulPass.prog (some (.inl .load)) (alu (enc w a) (enc w b) [] [] [] [] [])
      (some (.inr ())) (alu [] [] (enc w (a*b)) [] [] [] []) (mulCost w) := by
  set x := enc w a
  set y := enc w b
  have lx : x.length = w := enc_length _ _
  have ly : y.length = w := enc_length _ _
  have s1 : Trace mulPass.prog (some (.inl .load)) (alu x y [] [] [] [] [])
      (some (.inl .zero)) (alu [] y [] x.reverse [] [] []) (w+1) := by
    have m := mount_at (p := mulPass.prog) (ρ := lhsFactor) (r := transduce pass)
      (ι := fun _ => .inl .load) (ε := fun _ => .inl .zero) (a := ()) (e := ()) (fun _ => rfl)
      (alu x y [] [] [] [] []) (S₀ := alu x y [] [] [] [] [])
      (S₁ := alu [] y [] x.reverse [] [] []) (by simp) (by simp) (move_trace x [])
    rwa [lx] at m
  have s2 : Trace mulPass.prog (some (.inl .zero)) (alu [] y [] x.reverse [] [] [])
      (some (.inl .back)) (alu [] [] (List.replicate w false) x.reverse y.reverse [] []) (w+1) := by
    have m := mount_at (p := mulPass.prog) (ρ := rhsZero) (r := fork id (fun _ => false))
      (ι := fun _ => .inl .zero) (ε := fun _ => .inl .back) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] y [] x.reverse [] [] []) (S₀ := alu [] y [] x.reverse [] [] [])
      (S₁ := alu [] [] (List.replicate w false) x.reverse y.reverse [] [])
      (by simp) (by simp [← ly]) (fork_trace id (fun _ => false) y [] [])
    rwa [ly] at m
  have s3 : Trace mulPass.prog (some (.inl .back))
      (alu [] [] (List.replicate w false) x.reverse y.reverse [] [])
      (some (.inl (.run .start))) (alu [] y (List.replicate w false) x.reverse [] [] []) (w+1) := by
    have m := mount_at (p := mulPass.prog) (ρ := savedRhs) (r := transduce pass)
      (ι := fun _ => .inl .back) (ε := fun _ => .inl (.run .start)) (a := ()) (e := ())
      (fun _ => rfl) (alu [] [] (List.replicate w false) x.reverse y.reverse [] [])
      (S₀ := alu [] [] (List.replicate w false) x.reverse y.reverse [] [])
      (S₁ := alu [] y (List.replicate w false) x.reverse [] [] [])
      (by simp) (by simp) (move_trace y.reverse [])
    rwa [List.length_reverse,ly] at m
  have s4 : Trace mulPass.prog (some (.inl (.run .start)))
      (alu [] y (List.replicate w false) x.reverse [] [] [])
      (some (.inl .clean)) (alu [] y (enc w (a*b)) [] [] [] []) (Mul.ticks w w) := by
    have m := Mul.times_trace (Div.data (fun _ => []) []) mulPass.prog (.inl (.run .start))
      (fun e a c => .inl (.run (.feed e a c))) (.inl (.run .rewind)) (.inl .clean)
      rfl (fun _ _ _ => rfl) rfl x.reverse y (List.replicate w false) (by simp [ly])
    rw [List.length_reverse,lx,ly,product_enc] at m
    exact m
  have s5 : Trace mulPass.prog (some (.inl .clean)) (alu [] y (enc w (a*b)) [] [] [] [])
      (some (.inr ())) (alu [] [] (enc w (a*b)) [] [] [] []) (w+1) := by
    have m := mount_at (p := mulPass.prog) (ρ := drainRhs) (r := transduce discard)
      (ι := fun _ => .inl .clean) (ε := fun _ => .inr ()) (a := ()) (e := ()) (fun _ => rfl)
      (alu [] y (enc w (a*b)) [] [] [] []) (S₀ := alu [] y (enc w (a*b)) [] [] [] [])
      (S₁ := alu [] [] (enc w (a*b)) [] [] [] []) (by simp) (by simp) (drain_trace y [])
    rwa [ly] at m
  have h := (((s1.append s2).append s3).append s4).append s5
  rwa [show w+1+(Mul.ticks w w+(w+1+(w+1+(w+1)))) = mulCost w by unfold mulCost; omega] at h

end HasseCounting.Stack.Routines
