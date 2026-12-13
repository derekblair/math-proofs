import Mathproofs.Combinatorics.HammingBurningExact12

namespace H25Constant
open TernaryCover PackedFastFour

def accept25 (s : Vec 3) : Bool := decide (s 0 ≤ 8 ∧ s 1 ≤ 9 ∧ s 2 ≤ 10)

abbrev abcStep : Digit → Vec 3 := bump3 (representative .abc)

def abcWeight (_ : Unit) (d : Digit) : Nat :=
  26 * abcStep d 0 + abcStep d 1

def abcCols := List.replicate 25 ()

def constantCols := List.replicate 25 TripleKind.abc

def mask25 : List Nat := [0,1,2,26,27,52]

def base25 : Nat := 2^40

def packed25 : Nat :=
  ((base25^26 + base25 + 1)^25 * sumPow base25 mask25) / base25^217 % base25

theorem packed25_exact : packed25 = 134386895500 := by decide +kernel

theorem selector25 (a b c : Nat) (hs : a+b+c=25) :
    (mask25.map (26*a+b+·)).contains 217 = true ↔ a≤8 ∧ b≤9 ∧ c≤10 := by
  rw [List.contains_iff_mem]
  simp only [mask25, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Nat.add_zero]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h <;> omega
  · rintro ⟨ha,hb,hc⟩
    have hd : a=6 ∨ a=7 ∨ a=8 := by omega
    rcases hd with ha'|ha'|ha' <;> subst a <;> omega

theorem abcStep_sum (d : Digit) : abcStep d 0 + abcStep d 1 + abcStep d 2 = 1 := by
  cases d <;> rfl

theorem word_length_aux {w : List Digit} {n : Nat} (h : w ∈ words n) : w.length=n := by
  induction n generalizing w with
  | zero => simpa [words] using h
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at h
    rcases h with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩ <;> simp [ih hv]

theorem run_unit_weight (cs : List Unit) (w : List Digit) (s : Vec 3) :
    26 * run (fun _ : Unit => abcStep) s cs w 0 + run (fun _ : Unit => abcStep) s cs w 1 =
    26*s 0 + s 1 + exponent abcWeight cs w := by
  induction cs generalizing w s with
  | nil => rfl
  | cons c cs ih =>
    cases w with
    | nil => simp [run,exponent]
    | cons d ds =>
      rw [run,ih]
      simp only [plus, exponent, abcWeight]
      omega

theorem run_unit_total (cs : List Unit) (w : List Digit) (s : Vec 3)
    (h : w.length = cs.length) :
    run (fun _ : Unit => abcStep) s cs w 0 +
    run (fun _ : Unit => abcStep) s cs w 1 +
    run (fun _ : Unit => abcStep) s cs w 2 =
      s 0+s 1+s 2+cs.length := by
  induction cs generalizing w s with
  | nil => rfl
  | cons c cs ih =>
    cases w with
    | nil => simp at h
    | cons d ds =>
      have hl : ds.length=cs.length := by simpa using h
      rw [run,ih ds _ hl]
      simp only [plus,List.length_cons]
      have hsum := abcStep_sum d
      omega

theorem count_eq_on {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : count p xs = count q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem run_abc_same (n : Nat) (w : List Digit) (s : Vec 3) :
    run (fun _ : Unit => abcStep) s (List.replicate n ()) w =
    run (fun k => bump3 (representative k)) s (List.replicate n TripleKind.abc) w := by
  induction n generalizing w s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    cases w with
    | nil => rfl
    | cons d ds => exact ih ds _

theorem evaluate_abc (n : Nat) :
    evaluate base25 abcWeight (List.replicate n ()) = (base25^26 + base25 + 1)^n := by
  have hf : factor base25 abcWeight () = base25^26 + base25 + 1 := by
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change factor base25 abcWeight () * evaluate base25 abcWeight (List.replicate n ()) = _
    rw [hf, ih]
    exact (Nat.mul_comm _ _).trans (Nat.pow_succ _ _).symm

theorem packed25_mass :
    mass (fun k => bump3 (representative k)) accept25 constantCols (fun _ => 0) = packed25 := by
  unfold packed25
  rw [← evaluate_abc 25]
  rw [masked_coefficient base25 abcWeight (List.replicate 25 ()) (by decide)
    mask25 (by decide) 217]
  rw [mass_eq_word_count]
  change count _ (words 25) = count _ (words 25)
  apply count_eq_on
  intro w hw
  let s := run (fun _ : Unit => abcStep) (fun _ => 0) (List.replicate 25 ()) w
  have ht : s 0+s 1+s 2=25 := by
    simpa only [s, List.length_replicate, Nat.add_zero,Nat.zero_add] using
      run_unit_total (List.replicate 25 ()) w (fun _ => 0)
        (by rw [List.length_replicate]; exact word_length_aux hw)
  have he : exponent abcWeight (List.replicate 25 ()) w = 26*s 0+s 1 := by
    have hh := run_unit_weight (List.replicate 25 ()) w (fun _ => 0)
    change 26*s 0+s 1=26*0+0+exponent abcWeight _ _ at hh
    omega
  change accept25 (run _ _ (List.replicate 25 TripleKind.abc) w) =
    (mask25.map (exponent abcWeight (List.replicate 25 ()) w+·)).contains 217
  rw [← run_abc_same, he]
  apply Bool.eq_iff_iff.mpr
  rw [selector25 _ _ _ ht]
  simp [accept25,s]

theorem constant_abc_mass :
    mass (fun k => bump3 (representative k)) accept25 constantCols (fun _ => 0) = 134386895500 := by
  rw [packed25_mass, packed25_exact]

theorem constant_abc_mass_explicit :
    mass (fun k => bump3 (representative k))
      (fun v : Vec 3 => decide (v 0 ≤ 8 ∧ v 1 ≤ 9 ∧ v 2 ≤ 10))
      (List.replicate 25 TripleKind.abc) (fun _ => 0) = 134386895500 :=
  constant_abc_mass

#print axioms packed25_exact
#print axioms constant_abc_mass
end H25Constant

namespace TernaryCover
/-- The finite interval of ball masses, starting at radius r. -/
def ballSlice (n r : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => ternaryBallMass n r :: ballSlice n (r+1) k

def ballRowAdvanceFrom : Nat → List Nat → List Nat
  | _, [] => []
  | p, x::xs => (x+2*p) :: ballRowAdvanceFrom x xs

def ballRowAdvance : List Nat → List Nat
  | [] => []
  | x::xs => x :: ballRowAdvanceFrom x xs

def fastBallRow (width : Nat) : Nat → List Nat
  | 0 => List.replicate width 1
  | n+1 => ballRowAdvance (fastBallRow width n)

theorem ballSlice_zero_rows (r w : Nat) :
    ballSlice 0 r w = List.replicate w 1 := by
  induction w generalizing r with
  | zero => rfl
  | succ w ih =>
      rw [ballSlice, ternaryBallMass, ih]
      rfl

theorem ballRowAdvanceFrom_eq (n r k : Nat) :
    ballRowAdvanceFrom (ternaryBallMass n r) (ballSlice n (r+1) k) =
      ballSlice (n+1) (r+1) k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [ballSlice, ballRowAdvanceFrom, ternaryBallMass, ih]

theorem ballRowAdvance_eq (n w : Nat) :
    ballRowAdvance (ballSlice n 0 w) = ballSlice (n+1) 0 w := by
  cases w with
  | zero => rfl
  | succ w =>
      simp [ballSlice, ballRowAdvance, ternaryBallMass, ballRowAdvanceFrom_eq]

theorem fastBallRow_eq_slice (width n : Nat) :
    fastBallRow width n = ballSlice n 0 width := by
  induction n with
  | zero => simp [fastBallRow, ballSlice_zero_rows]
  | succ n ih => simp [fastBallRow, ih, ballRowAdvance_eq]

theorem ballSlice_succ (n r k : Nat) :
    ballSlice n r (k+1) = ballSlice n r k ++ [ternaryBallMass n (r+k)] := by
  induction k generalizing r with
  | zero => simp [ballSlice]
  | succ k ih =>
      change ternaryBallMass n r :: ballSlice n (r+1) (k+1) =
        (ternaryBallMass n r :: ballSlice n (r+1) k) ++
          [ternaryBallMass n (r+(k+1))]
      rw [ih (r+1)]
      simp only [List.cons_append]
      have hadd : (r+1)+k = r+(k+1) := by omega
      rw [hadd]

/-- Centers come in chronological order: radii are length−1 down to 0. -/
def descendingHammingBalls : List (List Digit) → List (List Digit → Bool)
  | [] => []
  | c::cs => inHammingBall c cs.length :: descendingHammingBalls cs

theorem descending_capacity (n : Nat) (cs : List (List Digit))
    (hc : ∀ c ∈ cs, c.length = n) :
    capacities (words n) (descendingHammingBalls cs) =
      (ballSlice n 0 cs.length).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hlen := hc c (by simp)
      have ht := ih (fun d hd => hc d (by simp [hd]))
      have hh : count (inHammingBall c cs.length) (words n) =
          ternaryBallMass n cs.length := by
        simpa only [hlen] using count_hamming_ball c cs.length
      change count (inHammingBall c cs.length) (words n) +
        capacities (words n) (descendingHammingBalls cs) =
          (ballSlice n 0 (cs.length+1)).sum
      rw [hh,ht,ballSlice_succ]
      simp [Nat.add_comm]

theorem fastBallRow25_values :
    fastBallRow 14 25 =
      [1,51,1251,19651,222051,1922211,13256611,74786211,351669411,
       1397672611,4744882851,13873638051,35174066851,77774924451] := by decide

theorem fastBallRow25_sum : (fastBallRow 14 25).sum = 133407062264 := by decide

theorem ballSlice25_sum : (ballSlice 25 0 14).sum = 133407062264 := by
  rw [← fastBallRow_eq_slice]
  exact fastBallRow25_sum

theorem descending_capacity25 (cs : List (List Digit))
    (hlen : cs.length = 14) (hc : ∀ c ∈ cs, c.length = 25) :
    capacities (words 25) (descendingHammingBalls cs) = 133407062264 := by
  rw [descending_capacity 25 cs hc, hlen]
  exact ballSlice25_sum

#print axioms fastBallRow_eq_slice
#print axioms fastBallRow25_values
#print axioms fastBallRow25_sum
#print axioms descending_capacity25
end TernaryCover

namespace HammingCover
open TernaryCover

def accept25 (v : Vec 3) : Bool :=
  decide (v 0 ≤ 8 ∧ v 1 ≤ 9 ∧ v 2 ≤ 10)

theorem accept25_iff (v : Vec 3) :
    accept25 v = true ↔ ∀ i, v i ≤ v3 8 9 10 i := by
  simp only [accept25, decide_eq_true_eq]
  constructor
  · rintro ⟨h0,h1,h2⟩ i
    exact Fin.cases h0 (fun i => Fin.cases h1 (fun i => Fin.cases h2 (fun j => Fin.elim0 j) i) i) i
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem all_distinct_lower25 (cs : List Triple) (h : cs.length = 25) :
    mass normalStep accept25 (List.replicate 25 .abc) (fun _ => 0) ≤
      mass bump3 accept25 cs (fun _ => 0) := by
  rw [normalize_triple_columns]
  have hl := abc_blocks_coarsen accept25 _ accept25_iff (cs.map tripleKind) [] (fun _ => 0)
  simpa [normalStep, h] using hl

def threeBalls25 (cs : List Triple) : List (List Digit → Bool) :=
  [inHammingBall (cs.map Prod.fst) 16,
    inHammingBall (cs.map (fun t => t.2.1)) 15,
    inHammingBall (cs.map (fun t => t.2.2)) 14]

theorem balance_run_25 {α : Type} {m : Nat}
    (step : α → Digit → Vec m) (i : Fin m) (f : α → Digit)
    (hs : ∀ c d, step c d i = bit (decide (d = f c)))
    (cs : List α) (w : List Digit)
    (hc : cs.length = 25) (hw : w.length = 25) :
    run step (fun _ => 0) cs w i + hamming (cs.map f) w = 25 := by
  rw [run_coordinate_matches step i f hs]
  have h := hamming_add_matches (cs.map f) w (by simp [hc,hw])
  simp only [List.length_map, hc] at h
  omega

theorem count_outside_three25 (cs : List Triple) (h : cs.length = 25) :
    mass bump3 accept25 cs (fun _ => 0) = count (outside (threeBalls25 cs)) (words 25) := by
  rw [mass_eq_word_count, h]
  apply count_congr_on_words
  intro w hw
  have hw' := member_word_length hw
  let M := run bump3 (fun _ => 0) cs w
  have h0 : M 0 + hamming (cs.map Prod.fst) w = 25 :=
    balance_run_25 bump3 0 Prod.fst (by intro c d; rfl) cs w h hw'
  have h1 : M 1 + hamming (cs.map (fun q => q.2.1)) w = 25 :=
    balance_run_25 bump3 1 (fun q => q.2.1) (by intro c d; rfl) cs w h hw'
  have h2 : M 2 + hamming (cs.map (fun q => q.2.2)) w = 25 :=
    balance_run_25 bump3 2 (fun q => q.2.2) (by intro c d; rfl) cs w h hw'
  apply Bool.eq_iff_iff.mpr
  simp [accept25, threeBalls25, outside, over, inHammingBall]
  change (M 0 ≤ 8 ∧ M 1 ≤ 9 ∧ M 2 ≤ 10) ↔
    (16 < hamming (cs.map Prod.fst) w ∧
     15 < hamming (cs.map (fun q => q.2.1)) w ∧
     14 < hamming (cs.map (fun q => q.2.2)) w)
  omega

theorem hamming25_has_eighteen : HasHammingBurningCover 25 18 := by
  let c : Fin 18 → List Digit := fun i => List.replicate 25
    (if i.val = 0 then .a else if i.val = 1 then .b else .c)
  refine ⟨c,?_,?_⟩
  · intro i
    simp [c]
  · intro w hw
    have hl := member_word_length hw
    have h := three_constants_upper w (by omega)
    simp only [hl] at h
    rcases h with h | h | h
    · exact ⟨0,by simpa [c] using h⟩
    · exact ⟨1,by simpa [c] using h⟩
    · exact ⟨2,by simpa [c] using h⟩

end HammingCover

namespace TernaryCover
open HammingCover

theorem descendingWitness (cs : List (List Digit)) (w : List Digit) :
    ∀ i : Fin cs.length, hamming (cs.get i) w ≤ cs.length-1-i.val →
      over (descendingHammingBalls cs) w = true := by
  induction cs with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    rintro ⟨j,hj⟩ hw
    cases j with
    | zero =>
      have hx : hamming x w ≤ xs.length := by
        change hamming x w ≤ xs.length+1-1-0 at hw
        simpa using hw
      simp [over, descendingHammingBalls, inHammingBall, hx]
    | succ j =>
      let i : Fin xs.length := ⟨j,by simpa using hj⟩
      change hamming (xs.get i) w ≤ xs.length+1-1-(j+1) at hw
      have hw' : hamming (xs.get i) w ≤ xs.length-1-i.val := by
        change hamming (xs.get i) w ≤ xs.length-1-j
        omega
      have hnext := ih i hw'
      change (inHammingBall x xs.length w || over (descendingHammingBalls xs) w) = true
      simp [hnext]

theorem length_ge_three_decompose {α : Type} (xs : List α) (h : 3 ≤ xs.length) :
    ∃ a b c tail, xs = a::b::c::tail := by
  cases xs with
  | nil => simp at h
  | cons a as =>
    cases as with
    | nil => simp at h
    | cons b bs =>
      cases bs with
      | nil => simp at h
      | cons c tail => exact ⟨a,b,c,tail,rfl⟩

theorem hamming25_no_seventeen : ¬ HasHammingBurningCover 25 17 := by
  rintro ⟨center,hcenter,hcover⟩
  let roster : List (List Digit) := List.ofFn center
  have hl : roster.length = 17 := by simp [roster]
  have hc : ∀ c ∈ roster, c.length = 25 := by
    intro c c_mem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp c_mem
    rw [← hi]
    exact hcenter i
  have hp : ∀ w ∈ words 25, over (descendingHammingBalls roster) w = true := by
    intro w hw
    obtain ⟨i, hi⟩ := hcover w hw
    let j : Fin roster.length := ⟨i.val,by simpa only [hl] using i.isLt⟩
    apply descendingWitness roster w j
    have hjEq : roster.get j = center i := by
      change (List.ofFn center)[j.val]'(by exact j.isLt) = center i
      rw [List.getElem_ofFn] <;> rfl
    rw [hjEq]
    simpa only [hl] using hi
  obtain ⟨a,b,c,tail,he⟩ := length_ge_three_decompose roster (by rw [hl]; decide)
  rw [he] at hl hc hp
  have ht : tail.length = 14 := by simp only [List.length_cons] at hl; omega
  have ha : a.length = 25 := hc a (by simp)
  have hb : b.length = 25 := hc b (by simp)
  have hcc : c.length = 25 := hc c (by simp)
  have htcap : capacities (words 25) (descendingHammingBalls tail) = 133407062264 :=
    descending_capacity25 tail ht (fun e he => hc e (by simp [he]))
  let q := (zipQuad a b c a).map Prod.fst
  obtain ⟨h0,h1,h2,_⟩ := zipQuad_project a b c a
    (hb.trans ha.symm) (hcc.trans ha.symm) rfl
  change q.map Prod.fst = a at h0
  change q.map (fun t => t.2.1) = b at h1
  change q.map (fun t => t.2.2) = c at h2
  have hq : q.length = 25 := by
    have hh := congrArg List.length h0
    simpa only [List.length_map,ha] using hh
  have h3 : threeBalls25 q = [inHammingBall a 16,inHammingBall b 15,inHammingBall c 14] :=
    by simp only [threeBalls25,h0,h1,h2]
  have hmass := all_distinct_lower25 q hq
  have hc25 : mass normalStep accept25 (List.replicate 25 .abc) (fun _ => 0) = 134386895500 :=
    H25Constant.constant_abc_mass_explicit
  rw [hc25, count_outside_three25 q hq,h3] at hmass
  have hh : capacities (words 25) (descendingHammingBalls tail) <
      count (outside [inHammingBall a 16,inHammingBall b 15,inHammingBall c 14]) (words 25) := by
    rw [htcap]
    exact Nat.lt_of_lt_of_le (by decide : 133407062264 < 134386895500) hmass
  apply prefix_obstruction (words 25)
    [inHammingBall a 16,inHammingBall b 15,inHammingBall c 14] (descendingHammingBalls tail) hh
  intro w hw
  have hword := hp w hw
  simpa [descendingHammingBalls, ht, over, Bool.or_assoc] using hword

/-- The least number of rounds in the ternary twenty-five-dimensional
Hamming ball-cover characterization of graph burning is eighteen. -/
theorem ternaryHamming25_burningNumber_eighteen :
    HasHammingBurningCover 25 18 ∧ ∀ k < 18, ¬ HasHammingBurningCover 25 k := by
  refine ⟨HammingCover.hamming25_has_eighteen,?_⟩
  intro k hk cover
  exact hamming25_no_seventeen (hammingBurning_mono 25 k 17 (by omega) cover)

#print axioms ternaryHamming25_burningNumber_eighteen
end TernaryCover
