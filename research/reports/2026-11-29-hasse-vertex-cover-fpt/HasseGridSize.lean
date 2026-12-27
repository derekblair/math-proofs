import HasseGridLayout

/-! The grid size and a word width on stacks. From the core length `h` and the number `n`
of labels in unary, flows lay down in unary the number of grid points of a core order's
term, `gridSize (types h) (2h+2) n`, and a width at which the grid filter's words are
exact. With the tables of `HasseGridLayout` the grid filter then runs from `h` and `n`
alone. -/
namespace HasseCounting.Stack.Layout
open Odometer Arith Routines Records

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Unary products and powers of two -/

/-- Add `x*y` in unary on `Z`, with `x` on `X` and `y` on `Y`. -/
def mulU (X X' Y Z T : K) : Flow K := times X X' (copyAll Y Z T)

/-- A bound on `mulU` for `x` and `y`. -/
def mulUCost (x y : ℕ) : ℕ := x*((2*y+2)+1)+x+2

theorem mulU_exact {X X' Y Z T : K} (h : [X,X',Y,Z,T].Nodup) {x y : ℕ} {s : Store K}
    (hX : s X = unary x) (hX' : s X' = []) (hY : s Y = unary y) (hT : s T = []) :
    Runs (mulU X X' Y Z T) s (s[Z ↦ unary (x*y) ++ s Z]) (mulUCost x y) := by
  have h' := h
  nodup_ne h'
  let S : ℕ → Store K := fun j => s[X ↦ unary (x-j)][X' ↦ unary j][Z ↦ unary (j*y) ++ s Z]
  have t := Grid.times_loop_exact (I := X) (I' := X') (p := copyAll Y Z T) (by assumption) x S
    (fun _ => 2*y+2) (fun j _ => by simp [S, *]) (fun j _ => by simp [S, *]) ?_
  · have init : S 0 = s := by
      have u0 : unary 0 = [] := rfl
      funext k
      simp only [S,Nat.sub_zero,Nat.zero_mul,u0,List.nil_append]
      chain_at k [Z,X',X]
    rw [init] at t
    refine t.congr ?_ ?_
    · funext k
      simp only [S]
      chain_at k [Z,X',X]
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mulUCost]
  · intro j hj
    refine (copyAll_runs (X := Y) (Y := Z) (T := T) (by assumption) (by assumption)
      (by assumption) (by simp [S, *])).congr ?_ (by simp [S, *])
    have e1 : unary y ++ (unary (j*y) ++ s Z) = unary ((j+1)*y) ++ s Z := by
      rw [unary_append_unary]
      congr 2
      ring
    have e2 : x - j - 1 = x - (j+1) := by omega
    funext k
    simp only [S,e2]
    chain_at k [Z,X',X]

theorem mulU_runs {X X' Y Z T : K} (h : [X,X',Y,Z,T].Nodup) {x y : ℕ} {s : Store K}
    (hX : s X = unary x) (hX' : s X' = []) (hY : s Y = unary y) (hT : s T = []) :
    RunsLE (mulU X X' Y Z T) s (s[Z ↦ unary (x*y) ++ s Z]) (mulUCost x y) :=
  (mulU_exact h hX hX' hY hT).le le_rfl

/-- Double the unary number on `P`. -/
def dbl (P D T : K) : Flow K := .seq (copyAll P D T) (.seq (copyAll D P T) (dropAll D))

/-- A bound on doubling `p`. -/
def dblCost (p : ℕ) : ℕ := (2*p+2) + ((2*p+2) + (p+1))

theorem dbl_exact {P D T : K} (h : [P,D,T].Nodup) {p : ℕ} {s : Store K}
    (hP : s P = unary p) (hD : s D = []) (hT : s T = []) :
    Runs (dbl P D T) s (s[P ↦ unary (2*p)]) (dblCost p) := by
  have h' := h
  nodup_ne h'
  have r1 := (copyAll_runs (X := P) (Y := D) (T := T) (by assumption) (by assumption)
    (by assumption) hT)
  have r2 := (copyAll_runs (X := D) (Y := P) (T := T) (s := s[D ↦ (s P).reverse ++ s D])
    (by assumption) (by assumption) (by assumption) (by simp [*]))
  have r3 := dropAll_eq (A := D) (unary p)
    (s := s[D ↦ (s P).reverse ++ s D][P ↦ (s[D ↦ (s P).reverse ++ s D] D).reverse ++
      s[D ↦ (s P).reverse ++ s D] P]) (by simp [*])
  refine (r1.seq (r2.seq r3)).congr ?_ (by simp [dblCost, *])
  have e : unary p ++ unary p = unary (2*p) := by rw [← unary_add,two_mul]
  funext k
  chain_at k [P,D]

theorem dbl_runs {P D T : K} (h : [P,D,T].Nodup) {p : ℕ} {s : Store K}
    (hP : s P = unary p) (hD : s D = []) (hT : s T = []) :
    RunsLE (dbl P D T) s (s[P ↦ unary (2*p)]) (dblCost p) :=
  (dbl_exact h hP hD hT).le le_rfl

/-- Lay `2^e` in unary on the empty stack `P`, with `e` on `E`. -/
def pow2U (E E' P D T : K) : Flow K := .seq (put P true) (times E E' (dbl P D T))

/-- A bound on `pow2U` for the exponent `e`. -/
def pow2Cost (e : ℕ) : ℕ := 1 + (e*(dblCost (2^e)+1)+e+2)

/-- The current power before pass `j` is `2^j`. Count the initial push,
the successful tests, the return scan and both terminating tests. -/
def pow2Ticks (e : ℕ) :=
  1 + ((∑ j ∈ Finset.range e, (dblCost (2^j) + 1)) + e + 2)

theorem pow2Ticks_le (e : ℕ) : pow2Ticks e ≤ pow2Cost e := by
  have bound : (∑ j ∈ Finset.range e, (dblCost (2^j) + 1)) ≤
      ∑ _j ∈ Finset.range e, (dblCost (2^e) + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have he := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (Finset.mem_range.mp hj).le
    unfold dblCost
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at bound
  unfold pow2Ticks pow2Cost
  omega

theorem pow2U_exact {E E' P D T : K} (h : [E,E',P,D,T].Nodup) {e : ℕ} {s : Store K}
    (hE : s E = unary e) (hE' : s E' = []) (hP : s P = []) (hD : s D = []) (hT : s T = []) :
    Runs (pow2U E E' P D T) s (s[P ↦ unary (2^e)]) (pow2Ticks e) := by
  have h' := h
  nodup_ne h'
  let S : ℕ → Store K := fun j => s[E ↦ unary (e-j)][E' ↦ unary j][P ↦ unary (2^j)]
  have r1 : Runs (put P true) s (S 0) 1 := by
    refine (put_runs P true s).congr ?_ rfl
    have u0 : unary 0 = [] := rfl
    have u1 : unary 1 = [true] := rfl
    funext k
    simp only [S,Nat.sub_zero,pow_zero,u0,u1]
    chain_at k [P,E',E]
  have t := Grid.times_loop_exact (I := E) (I' := E') (p := dbl P D T) (by assumption) e S
    (fun j => dblCost (2^j)) (fun j _ => by simp [S, *]) (fun j _ => by simp [S, *]) ?_
  · refine (r1.seq t).congr ?_ rfl
    funext k
    simp only [S]
    chain_at k [P,E',E]
  · intro j hj
    refine (dbl_exact (P := P) (D := D) (T := T) (by nodup_intro) (p := 2^j) (by simp [S, *])
      (by simp [S, *]) (by simp [S, *])).congr ?_ rfl
    have e1 : 2*2^j = 2^(j+1) := by ring
    have e2 : e - j - 1 = e - (j+1) := by omega
    funext k
    simp only [S,e1,e2]
    chain_at k [P,E',E]

theorem pow2U_runs {E E' P D T : K} (h : [E,E',P,D,T].Nodup) {e : ℕ} {s : Store K}
    (hE : s E = unary e) (hE' : s E' = []) (hP : s P = []) (hD : s D = []) (hT : s T = []) :
    RunsLE (pow2U E E' P D T) s (s[P ↦ unary (2^e)]) (pow2Cost e) :=
  (pow2U_exact h hE hE' hP hD hT).le (pow2Ticks_le e)

/-! ### Unary moves with explicit values -/

theorem copyU_exact {X Y T : K} (h : [X,Y,T].Nodup) {x y v : ℕ} {s : Store K}
    (hX : s X = unary x) (hY : s Y = unary y) (hT : s T = []) (hv : x + y = v) :
    Runs (copyAll X Y T) s (s[Y ↦ unary v]) (2*x+2) := by
  have h' := h
  nodup_ne h'
  refine (copyAll_runs (X := X) (Y := Y) (by assumption) (by assumption) (by assumption) hT).congr
    ?_ (by simp [hX])
  rw [hX,hY,reverse_unary,← unary_add,hv]

theorem copyU_runs {X Y T : K} (h : [X,Y,T].Nodup) {x y v : ℕ} {s : Store K}
    (hX : s X = unary x) (hY : s Y = unary y) (hT : s T = []) (hv : x + y = v) :
    RunsLE (copyAll X Y T) s (s[Y ↦ unary v]) (2*x+2) :=
  (copyU_exact h hX hY hT hv).le le_rfl

theorem putU_exact {A : K} {a : ℕ} {s : Store K} (hA : s A = unary a) :
    Runs (put A true) s (s[A ↦ unary (a+1)]) 1 :=
  (put_runs A true s).congr (by rw [hA,unary_succ]) rfl

theorem putU_runs {A : K} {a : ℕ} {s : Store K} (hA : s A = unary a) :
    RunsLE (put A true) s (s[A ↦ unary (a+1)]) 1 :=
  (putU_exact hA).le le_rfl

theorem dropU_exact {A : K} {a : ℕ} {s : Store K} (hA : s A = unary a) :
    Runs (dropAll A) s (s[A ↦ []]) (a+1) :=
  (dropAll_eq (unary a) hA).congr rfl (by simp)

theorem dropU_runs {A : K} {a : ℕ} {s : Store K} (hA : s A = unary a) :
    RunsLE (dropAll A) s (s[A ↦ []]) (a+1) :=
  (dropU_exact hA).le le_rfl

theorem mulU_exact' {X X' Y Z T : K} (h : [X,X',Y,Z,T].Nodup) {x y z v : ℕ} {s : Store K}
    (hX : s X = unary x) (hX' : s X' = []) (hY : s Y = unary y) (hZ : s Z = unary z)
    (hT : s T = []) (hv : x*y + z = v) :
    Runs (mulU X X' Y Z T) s (s[Z ↦ unary v]) (mulUCost x y) :=
  (mulU_exact h hX hX' hY hT).congr (by rw [hZ,← unary_add,hv]) rfl

theorem mulU_runs' {X X' Y Z T : K} (h : [X,X',Y,Z,T].Nodup) {x y z v : ℕ} {s : Store K}
    (hX : s X = unary x) (hX' : s X' = []) (hY : s Y = unary y) (hZ : s Z = unary z)
    (hT : s T = []) (hv : x*y + z = v) :
    RunsLE (mulU X X' Y Z T) s (s[Z ↦ unary v]) (mulUCost x y) :=
  (mulU_exact' h hX hX' hY hZ hT hv).le le_rfl

/-! ### The sizes of the grid -/

/-- The number of grid points of a core order's term, for the core length `h` and `n`
labels. -/
def points (h n : ℕ) : ℕ := gridSize (types h) (2*h+2) n

/-- A width at which the grid filter's words are exact. -/
def width (h n : ℕ) : ℕ := types h * ((2*h+2)*types h + (points h n + types h))

/-- At the width `width h n` the words of the grid filter are exact: the width condition
of `Grid.fixed_grid` holds for every core order of length `h` over `n` labels. -/
theorem width_ok (h n : ℕ) :
    (types h).factorial * (1 + points h n * (2*h+2)^(types h - 1))^(types h) <
      2^(width h n) := by
  have r1 : 1 ≤ types h := by
    unfold types
    nlinarith [Nat.zero_le h]
  have m1 : 1 ≤ 2*h+2 := by omega
  unfold width
  generalize points h n = G
  generalize types h = r at r1 ⊢
  generalize 2*h+2 = m at m1 ⊢
  have f1 : r.factorial ≤ r^r := Nat.factorial_le_pow r
  have f2 : r^r < 2^(r*r) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left r.lt_two_pow_self (by omega)
  have g1 : m^(r-1) ≤ 2^(m*r) :=
    calc m^(r-1) ≤ m^r := Nat.pow_le_pow_right m1 (by omega)
      _ ≤ (2^m)^r := Nat.pow_le_pow_left m.lt_two_pow_self.le r
      _ = 2^(m*r) := (pow_mul 2 m r).symm
  have g2 : G + 1 ≤ 2^G := G.lt_two_pow_self
  have g3 : 1 ≤ 2^(m*r) := Nat.one_le_two_pow
  have x1 : 1 + G*m^(r-1) ≤ 2^(G+m*r) :=
    calc 1 + G*m^(r-1) ≤ 1 + G*2^(m*r) := by
          have := Nat.mul_le_mul_left G g1
          omega
      _ ≤ (G+1)*2^(m*r) := by
          rw [Nat.add_mul,Nat.one_mul]
          omega
      _ ≤ 2^G*2^(m*r) := Nat.mul_le_mul_right _ g2
      _ = 2^(G+m*r) := (pow_add 2 G (m*r)).symm
  have x2 : (1 + G*m^(r-1))^r ≤ 2^((G+m*r)*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left x1 r
  have x3 : 0 < (1 + G*m^(r-1))^r := Nat.pow_pos (by omega)
  have e : 2^(r*(m*r + (G + r))) = 2^(r*r) * 2^((G+m*r)*r) := by
    rw [← pow_add]
    congr 1
    ring
  rw [e]
  calc r.factorial * (1 + G*m^(r-1))^r ≤ r^r * (1 + G*m^(r-1))^r := Nat.mul_le_mul_right _ f1
    _ < 2^(r*r) * (1 + G*m^(r-1))^r := Nat.mul_lt_mul_of_pos_right f2 x3
    _ ≤ 2^(r*r) * 2^((G+m*r)*r) := Nat.mul_le_mul_left _ x2

section Sizes
variable (r : Reg → K)

/-- Lay `types h` in unary on `R`, with `h` on `H`. -/
def typesF : Flow K :=
  .seq (copyAll (r .H) (r .X) (r .T)) (.seq (put (r .X) true)
    (.seq (copyAll (r .H) (r .Y) (r .T)) (.seq (put (r .Y) true)
      (.seq (mulU (r .X) (r .N') (r .Y) (r .R) (r .T)) (.seq (copyAll (r .H) (r .R) (r .T))
        (.seq (dropAll (r .X)) (dropAll (r .Y))))))))

/-- Lay `2h+2` in unary on `Y`, with `h` on `H`. -/
def slotsF : Flow K :=
  .seq (copyAll (r .H) (r .Y) (r .T)) (.seq (copyAll (r .H) (r .Y) (r .T))
    (.seq (put (r .Y) true) (put (r .Y) true)))

/-- Lay `gridSize ρ m n` in unary on the grid filter's counter, with `ρ` on `R`, `m` on `Y`
and `n` on `Nv`. -/
def pointsF : Flow K :=
  .seq (copyAll (r .R) (r .A) (r .T)) (.seq (copyAll (r .Y) (r .A) (r .T))
  (.seq (pow2U (r .A) (r .N') (r .Acc) (r .D) (r .T)) (.seq (dropAll (r .A))
  (.seq (copyAll (r .Y) (r .X) (r .T)) (.seq (put (r .X) true)
  (.seq (mulU (r .X) (r .N') (r .Y) (r .S1) (r .T)) (.seq (dropAll (r .X))
  (.seq (mulU (r .S1) (r .N') (r .Acc) (r .S2) (r .T)) (.seq (dropAll (r .S1))
  (.seq (dropAll (r .Acc)) (.seq (mulU (r .R) (r .N') (r .S2) (r (.grid .G)) (r .T))
  (.seq (dropAll (r .S2)) (.seq (copyAll (r .Nv) (r (.grid .G)) (r .T))
    (put (r (.grid .G)) true))))))))))))))

/-- Lay `ρ(mρ+g+ρ)+1` in unary on `Wd`, with `ρ` on `R`, `m` on `Y` and `g` on the grid
filter's counter. -/
def widthF : Flow K :=
  .seq (copyAll (r .R) (r .X) (r .T)) (.seq (copyAll (r (.grid .G)) (r .X) (r .T))
  (.seq (mulU (r .Y) (r .N') (r .R) (r .X) (r .T))
  (.seq (mulU (r .R) (r .N') (r .X) (r .Wd) (r .T))
  (.seq (put (r .Wd) true) (dropAll (r .X))))))

/-- Lay the number of grid points and the width, from the core length on `H` and the
number of labels on `Nv`. -/
def sizes : Flow K :=
  .seq (typesF r) (.seq (slotsF r) (.seq (pointsF r) (.seq (widthF r)
    (.seq (dropAll (r .Y)) (dropAll (r .R))))))

/-- The grid filter of a core order's term from the core length and the number of
labels. -/
def gridOf : Flow K := .seq (sizes r) (gridMask r)

end Sizes

/-- Bounds on the size flows. -/
def typesCost (h : ℕ) : ℕ :=
  (2*h+2) + 1 + (2*h+2) + 1 + mulUCost (h+1) (h+1) + (2*h+2) + (h+2) + (h+2)

def slotsCost (h : ℕ) : ℕ := (2*h+2) + (2*h+2) + 1 + 1

/-- The sole varying loop cost in the four size builders is the
doubling loop. Keep its charge explicit for both the clock and budget. -/
def pointSizeCharge (ρ m n doubles : ℕ) : ℕ :=
  (2*ρ+2) + (2*m+2) + doubles + (m+ρ+1) + (2*m+2) + 1 + mulUCost (m+1) m + (m+2) +
    mulUCost ((m+1)*m) (2^(m+ρ)) + ((m+1)*m+1) + (2^(m+ρ)+1) +
    mulUCost ρ ((m+1)*m*2^(m+ρ)) + ((m+1)*m*2^(m+ρ)+1) + (2*n+2) + 1

def pointsCost (ρ m n : ℕ) : ℕ := pointSizeCharge ρ m n (pow2Cost (m+ρ))

def pointSizeTicks (ρ m n : ℕ) : ℕ := pointSizeCharge ρ m n (pow2Ticks (m+ρ))

theorem pointSizeTicks_le (ρ m n : ℕ) : pointSizeTicks ρ m n ≤ pointsCost ρ m n := by
  have := pow2Ticks_le (m+ρ)
  unfold pointSizeTicks pointsCost pointSizeCharge
  omega

def widthCost (ρ m g : ℕ) : ℕ :=
  (2*ρ+2) + (2*g+2) + mulUCost m ρ + mulUCost ρ (m*ρ+(g+ρ)) + 1 + (m*ρ+(g+ρ)+1)

def sizeCharge (h n gridTime : ℕ) : ℕ :=
  typesCost h + slotsCost h + gridTime +
    widthCost (types h) (2*h+2) (points h n) + (2*h+3) + (types h+1)

def sizesCost (h n : ℕ) : ℕ := sizeCharge h n (pointsCost (types h) (2*h+2) n)

def sizesTicks (h n : ℕ) : ℕ := sizeCharge h n (pointSizeTicks (types h) (2*h+2) n)

theorem sizesTicks_le (h n : ℕ) : sizesTicks h n ≤ sizesCost h n := by
  have := pointSizeTicks_le (types h) (2*h+2) n
  unfold sizesTicks sizesCost sizeCharge
  omega

theorem points_succ (h n : ℕ) : points h (n+1) = points h n + 1 := by
  unfold points gridSize
  omega

theorem width_succ (h n : ℕ) : width h (n+1) = width h n + types h := by
  unfold width
  rw [points_succ]
  ring

theorem sizesTicks_succ (h n : ℕ) :
    sizesTicks h (n+1) = sizesTicks h n + (2 * types h + 5) := by
  unfold sizesTicks sizeCharge pointSizeTicks pointSizeCharge widthCost mulUCost
  rw [points_succ]
  ring

variable {r : Reg → K}

theorem typesF_exact (hr : Function.Injective r) {h : ℕ} {s : Store K}
    (hH : s (r .H) = unary h) (hX : s (r .X) = []) (hY : s (r .Y) = []) (hN' : s (r .N') = [])
    (hR : s (r .R) = []) (hT : s (r .T) = []) :
    Runs (typesF r) s (s[r .R ↦ unary (types h)]) (typesCost h) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have nd : ∀ l : List Reg, l.Nodup → (l.map r).Nodup := fun l hl => hl.map hr
  have u0 : unary 0 = [] := rfl
  let s1 := s[r .X ↦ unary h]
  let s2 := s1[r .X ↦ unary (h+1)]
  let s3 := s2[r .Y ↦ unary h]
  let s4 := s3[r .Y ↦ unary (h+1)]
  let s5 := s4[r .R ↦ unary ((h+1)*(h+1))]
  let s6 := s5[r .R ↦ unary (types h)]
  let s7 := s6[r .X ↦ []]
  have c1 : Runs (copyAll (r .H) (r .X) (r .T)) s s1 (2*h+2) :=
    copyU_exact (by simpa using nd [.H,.X,.T] (by decide)) (y := 0) hH (by simp [hX,u0]) hT
      (by omega)
  have c2 : Runs (put (r .X) true) s1 s2 1 := putU_exact (by simp [s1])
  have c3 : Runs (copyAll (r .H) (r .Y) (r .T)) s2 s3 (2*h+2) :=
    copyU_exact (by simpa using nd [.H,.Y,.T] (by decide)) (y := 0) (by simp [s2,s1,ne,hH])
      (by simp [s2,s1,ne,hY,u0]) (by simp [s2,s1,ne,hT]) (by omega)
  have c4 : Runs (put (r .Y) true) s3 s4 1 := putU_exact (by simp [s3])
  have c5 : Runs (mulU (r .X) (r .N') (r .Y) (r .R) (r .T)) s4 s5 (mulUCost (h+1) (h+1)) :=
    mulU_exact' (by simpa using nd [.X,.N',.Y,.R,.T] (by decide)) (z := 0)
      (by simp [s4,s3,s2,ne]) (by simp [s4,s3,s2,s1,ne,hN']) (by simp [s4])
      (by simp [s4,s3,s2,s1,ne,hR,u0]) (by simp [s4,s3,s2,s1,ne,hT]) (by omega)
  have c6 : Runs (copyAll (r .H) (r .R) (r .T)) s5 s6 (2*h+2) :=
    copyU_exact (by simpa using nd [.H,.R,.T] (by decide)) (y := (h+1)*(h+1))
      (by simp [s5,s4,s3,s2,s1,ne,hH]) (by simp [s5]) (by simp [s5,s4,s3,s2,s1,ne,hT])
      (by unfold types; ring)
  have c7 : Runs (dropAll (r .X)) s6 s7 (h+2) :=
    dropU_exact (a := h+1) (by simp [s6,s5,s4,s3,s2,ne])
  have c8 : Runs (dropAll (r .Y)) s7 (s7[r .Y ↦ []]) (h+2) :=
    dropU_exact (a := h+1) (by simp [s7,s6,s5,s4,ne])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq c8))))))).congr ?_
    (by unfold typesCost; omega)
  funext k
  simp only [s7,s6,s5,s4,s3,s2,s1]
  chain_at k [r .X,r .Y,r .R]

theorem typesF_runs (hr : Function.Injective r) {h : ℕ} {s : Store K}
    (hH : s (r .H) = unary h) (hX : s (r .X) = []) (hY : s (r .Y) = []) (hN' : s (r .N') = [])
    (hR : s (r .R) = []) (hT : s (r .T) = []) :
    RunsLE (typesF r) s (s[r .R ↦ unary (types h)]) (typesCost h) :=
  (typesF_exact hr hH hX hY hN' hR hT).le le_rfl

theorem slotsF_exact (hr : Function.Injective r) {h : ℕ} {s : Store K}
    (hH : s (r .H) = unary h) (hY : s (r .Y) = []) (hT : s (r .T) = []) :
    Runs (slotsF r) s (s[r .Y ↦ unary (2*h+2)]) (slotsCost h) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have nd : ∀ l : List Reg, l.Nodup → (l.map r).Nodup := fun l hl => hl.map hr
  have u0 : unary 0 = [] := rfl
  have n3 : [r .H,r .Y,r .T].Nodup := by simpa using nd [.H,.Y,.T] (by decide)
  have c1 : Runs (copyAll (r .H) (r .Y) (r .T)) s (s[r .Y ↦ unary h]) (2*h+2) :=
    copyU_exact n3 (y := 0) hH (by simp [hY,u0]) hT (by omega)
  have c2 : Runs (copyAll (r .H) (r .Y) (r .T)) (s[r .Y ↦ unary h])
      (s[r .Y ↦ unary h][r .Y ↦ unary (h+h)]) (2*h+2) :=
    copyU_exact n3 (y := h) (by simp [ne,hH]) (by simp) (by simp [ne,hT]) rfl
  have c3 := putU_exact (A := r .Y) (a := h+h) (s := s[r .Y ↦ unary h][r .Y ↦ unary (h+h)])
    (by simp)
  have c4 := putU_exact (A := r .Y) (a := h+h+1)
    (s := s[r .Y ↦ unary h][r .Y ↦ unary (h+h)][r .Y ↦ unary (h+h+1)]) (by simp)
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ (by unfold slotsCost; omega)
  have e : h+h+1+1 = 2*h+2 := by omega
  simp only [Function.update_idem,e]

theorem slotsF_runs (hr : Function.Injective r) {h : ℕ} {s : Store K}
    (hH : s (r .H) = unary h) (hY : s (r .Y) = []) (hT : s (r .T) = []) :
    RunsLE (slotsF r) s (s[r .Y ↦ unary (2*h+2)]) (slotsCost h) :=
  (slotsF_exact hr hH hY hT).le le_rfl

theorem pointsF_exact (hr : Function.Injective r) {ρ m n : ℕ} {s : Store K}
    (hR : s (r .R) = unary ρ) (hY : s (r .Y) = unary m) (hNv : s (r .Nv) = unary n)
    (hA : s (r .A) = []) (hAcc : s (r .Acc) = []) (hD : s (r .D) = []) (hX : s (r .X) = [])
    (hS1 : s (r .S1) = []) (hS2 : s (r .S2) = []) (hN' : s (r .N') = [])
    (hG : s (r (.grid .G)) = []) (hT : s (r .T) = []) :
    Runs (pointsF r) s (s[r (.grid .G) ↦ unary (gridSize ρ m n)]) (pointSizeTicks ρ m n) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have nd : ∀ l : List Reg, l.Nodup → (l.map r).Nodup := fun l hl => hl.map hr
  have u0 : unary 0 = [] := rfl
  let s1 := s[r .A ↦ unary ρ]
  let s2 := s1[r .A ↦ unary (m+ρ)]
  let s3 := s2[r .Acc ↦ unary (2^(m+ρ))]
  let s4 := s3[r .A ↦ []]
  let s5 := s4[r .X ↦ unary m]
  let s6 := s5[r .X ↦ unary (m+1)]
  let s7 := s6[r .S1 ↦ unary ((m+1)*m)]
  let s8 := s7[r .X ↦ []]
  let s9 := s8[r .S2 ↦ unary ((m+1)*m*2^(m+ρ))]
  let s10 := s9[r .S1 ↦ []]
  let s11 := s10[r .Acc ↦ []]
  let s12 := s11[r (.grid .G) ↦ unary (ρ*((m+1)*m*2^(m+ρ)))]
  let s13 := s12[r .S2 ↦ []]
  let s14 := s13[r (.grid .G) ↦ unary (n+ρ*((m+1)*m*2^(m+ρ)))]
  have c1 : Runs (copyAll (r .R) (r .A) (r .T)) s s1 (2*ρ+2) :=
    copyU_exact (by simpa using nd [.R,.A,.T] (by decide)) (y := 0) hR (by simp [hA,u0]) hT
      (by omega)
  have c2 : Runs (copyAll (r .Y) (r .A) (r .T)) s1 s2 (2*m+2) :=
    copyU_exact (by simpa using nd [.Y,.A,.T] (by decide)) (by simp [s1,ne,hY]) (by simp [s1])
      (by simp [s1,ne,hT]) rfl
  have c3 : Runs (pow2U (r .A) (r .N') (r .Acc) (r .D) (r .T)) s2 s3 (pow2Ticks (m+ρ)) :=
    pow2U_exact (by simpa using nd [.A,.N',.Acc,.D,.T] (by decide)) (by simp [s2])
      (by simp [s2,s1,ne,hN']) (by simp [s2,s1,ne,hAcc]) (by simp [s2,s1,ne,hD])
      (by simp [s2,s1,ne,hT])
  have c4 : Runs (dropAll (r .A)) s3 s4 (m+ρ+1) := dropU_exact (by simp [s3,s2,ne])
  have c5 : Runs (copyAll (r .Y) (r .X) (r .T)) s4 s5 (2*m+2) :=
    copyU_exact (by simpa using nd [.Y,.X,.T] (by decide)) (y := 0)
      (by simp [s4,s3,s2,s1,ne,hY]) (by simp [s4,s3,s2,s1,ne,hX,u0])
      (by simp [s4,s3,s2,s1,ne,hT]) (by omega)
  have c6 : Runs (put (r .X) true) s5 s6 1 := putU_exact (by simp [s5])
  have c7 : Runs (mulU (r .X) (r .N') (r .Y) (r .S1) (r .T)) s6 s7 (mulUCost (m+1) m) :=
    mulU_exact' (by simpa using nd [.X,.N',.Y,.S1,.T] (by decide)) (z := 0) (by simp [s6])
      (by simp [s6,s5,s4,s3,s2,s1,ne,hN']) (by simp [s6,s5,s4,s3,s2,s1,ne,hY])
      (by simp [s6,s5,s4,s3,s2,s1,ne,hS1,u0]) (by simp [s6,s5,s4,s3,s2,s1,ne,hT]) (by omega)
  have c8 : Runs (dropAll (r .X)) s7 s8 (m+2) := dropU_exact (by simp [s7,s6,ne])
  have c9 : Runs (mulU (r .S1) (r .N') (r .Acc) (r .S2) (r .T)) s8 s9
      (mulUCost ((m+1)*m) (2^(m+ρ))) :=
    mulU_exact' (by simpa using nd [.S1,.N',.Acc,.S2,.T] (by decide)) (z := 0)
      (by simp [s8,s7,ne]) (by simp [s8,s7,s6,s5,s4,s3,s2,s1,ne,hN'])
      (by simp [s8,s7,s6,s5,s4,s3,ne]) (by simp [s8,s7,s6,s5,s4,s3,s2,s1,ne,hS2,u0])
      (by simp [s8,s7,s6,s5,s4,s3,s2,s1,ne,hT]) (by ring)
  have c10 : Runs (dropAll (r .S1)) s9 s10 ((m+1)*m+1) := dropU_exact (by simp [s9,s8,s7,ne])
  have c11 : Runs (dropAll (r .Acc)) s10 s11 (2^(m+ρ)+1) :=
    dropU_exact (by simp [s10,s9,s8,s7,s6,s5,s4,s3,ne])
  have c12 : Runs (mulU (r .R) (r .N') (r .S2) (r (.grid .G)) (r .T)) s11 s12
      (mulUCost ρ ((m+1)*m*2^(m+ρ))) :=
    mulU_exact' (by simpa using nd [.R,.N',.S2,.grid .G,.T] (by decide)) (z := 0)
      (by simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hR])
      (by simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hN']) (by simp [s11,s10,s9,ne])
      (by simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hG,u0])
      (by simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hT]) (by omega)
  have c13 : Runs (dropAll (r .S2)) s12 s13 ((m+1)*m*2^(m+ρ)+1) :=
    dropU_exact (by simp [s12,s11,s10,s9,ne])
  have c14 : Runs (copyAll (r .Nv) (r (.grid .G)) (r .T)) s13 s14 (2*n+2) :=
    copyU_exact (by simpa using nd [.Nv,.grid .G,.T] (by decide))
      (y := ρ*((m+1)*m*2^(m+ρ)))
      (by simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hNv]) (by simp [s13,s12,ne])
      (by simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,ne,hT]) rfl
  have c15 := putU_exact (A := r (.grid .G)) (a := n+ρ*((m+1)*m*2^(m+ρ))) (s := s14)
    (by simp [s14])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq
    (c11.seq (c12.seq (c13.seq (c14.seq c15)))))))))))))).congr ?_
    (by unfold pointSizeTicks pointSizeCharge; omega)
  have e : n + ρ*((m+1)*m*2^(m+ρ)) + 1 = gridSize ρ m n := by
    unfold gridSize CoMoMParameterDegree.degreeBound
    rw [pow_add]
    ring
  funext k
  simp only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,e]
  chain_at k [r (.grid .G),r .S2,r .S1,r .Acc,r .X,r .A]

theorem pointsF_runs (hr : Function.Injective r) {ρ m n : ℕ} {s : Store K}
    (hR : s (r .R) = unary ρ) (hY : s (r .Y) = unary m) (hNv : s (r .Nv) = unary n)
    (hA : s (r .A) = []) (hAcc : s (r .Acc) = []) (hD : s (r .D) = []) (hX : s (r .X) = [])
    (hS1 : s (r .S1) = []) (hS2 : s (r .S2) = []) (hN' : s (r .N') = [])
    (hG : s (r (.grid .G)) = []) (hT : s (r .T) = []) :
    RunsLE (pointsF r) s (s[r (.grid .G) ↦ unary (gridSize ρ m n)]) (pointsCost ρ m n) :=
  (pointsF_exact hr hR hY hNv hA hAcc hD hX hS1 hS2 hN' hG hT).le (pointSizeTicks_le ρ m n)

theorem widthF_exact (hr : Function.Injective r) {ρ m g : ℕ} {s : Store K}
    (hR : s (r .R) = unary ρ) (hY : s (r .Y) = unary m) (hG : s (r (.grid .G)) = unary g)
    (hX : s (r .X) = []) (hN' : s (r .N') = []) (hW : s (r .Wd) = []) (hT : s (r .T) = []) :
    Runs (widthF r) s (s[r .Wd ↦ unary (ρ*(m*ρ+(g+ρ))+1)]) (widthCost ρ m g) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have nd : ∀ l : List Reg, l.Nodup → (l.map r).Nodup := fun l hl => hl.map hr
  have u0 : unary 0 = [] := rfl
  let s1 := s[r .X ↦ unary ρ]
  let s2 := s1[r .X ↦ unary (g+ρ)]
  let s3 := s2[r .X ↦ unary (m*ρ+(g+ρ))]
  let s4 := s3[r .Wd ↦ unary (ρ*(m*ρ+(g+ρ)))]
  let s5 := s4[r .Wd ↦ unary (ρ*(m*ρ+(g+ρ))+1)]
  have c1 : Runs (copyAll (r .R) (r .X) (r .T)) s s1 (2*ρ+2) :=
    copyU_exact (by simpa using nd [.R,.X,.T] (by decide)) (y := 0) hR (by simp [hX,u0]) hT
      (by omega)
  have c2 : Runs (copyAll (r (.grid .G)) (r .X) (r .T)) s1 s2 (2*g+2) :=
    copyU_exact (by simpa using nd [.grid .G,.X,.T] (by decide)) (by simp [s1,ne,hG])
      (by simp [s1]) (by simp [s1,ne,hT]) rfl
  have c3 : Runs (mulU (r .Y) (r .N') (r .R) (r .X) (r .T)) s2 s3 (mulUCost m ρ) :=
    mulU_exact' (by simpa using nd [.Y,.N',.R,.X,.T] (by decide)) (by simp [s2,s1,ne,hY])
      (by simp [s2,s1,ne,hN']) (by simp [s2,s1,ne,hR]) (by simp [s2]) (by simp [s2,s1,ne,hT])
      rfl
  have c4 : Runs (mulU (r .R) (r .N') (r .X) (r .Wd) (r .T)) s3 s4
      (mulUCost ρ (m*ρ+(g+ρ))) :=
    mulU_exact' (by simpa using nd [.R,.N',.X,.Wd,.T] (by decide)) (z := 0)
      (by simp [s3,s2,s1,ne,hR]) (by simp [s3,s2,s1,ne,hN']) (by simp [s3])
      (by simp [s3,s2,s1,ne,hW,u0]) (by simp [s3,s2,s1,ne,hT]) (by omega)
  have c5 : Runs (put (r .Wd) true) s4 s5 1 := putU_exact (by simp [s4])
  have c6 : Runs (dropAll (r .X)) s5 (s5[r .X ↦ []]) (m*ρ+(g+ρ)+1) :=
    dropU_exact (by simp [s5,s4,s3,ne])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).congr ?_
    (by unfold widthCost; omega)
  funext k
  simp only [s5,s4,s3,s2,s1]
  chain_at k [r .X,r .Wd]

theorem widthF_runs (hr : Function.Injective r) {ρ m g : ℕ} {s : Store K}
    (hR : s (r .R) = unary ρ) (hY : s (r .Y) = unary m) (hG : s (r (.grid .G)) = unary g)
    (hX : s (r .X) = []) (hN' : s (r .N') = []) (hW : s (r .Wd) = []) (hT : s (r .T) = []) :
    RunsLE (widthF r) s (s[r .Wd ↦ unary (ρ*(m*ρ+(g+ρ))+1)]) (widthCost ρ m g) :=
  (widthF_exact hr hR hY hG hX hN' hW hT).le le_rfl

/-- The stacks at the start: the core length on `H`, the number of labels on `Nv`, and
every other stack empty. -/
structure Input (r : Reg → K) (h n : ℕ) (s : Store K) : Prop where
  core : s (r .H) = unary h
  labels : s (r .Nv) = unary n
  empty : ∀ x, x ∉ [Reg.H,.Nv] → s (r x) = []

theorem sizes_exact (hr : Function.Injective r) {h n : ℕ} {s : Store K} (hs : Input r h n s) :
    Runs (sizes r) s
      (s[r (.grid .G) ↦ unary (points h n)][r .Wd ↦ unary (width h n + 1)]) (sizesTicks h n) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have e : ∀ x, x ∉ [Reg.H,.Nv] → s (r x) = [] := hs.empty
  have hH := hs.core
  have hNv := hs.labels
  have hX : s (r .X) = [] := e _ (by decide)
  have hY : s (r .Y) = [] := e _ (by decide)
  have hN' : s (r .N') = [] := e _ (by decide)
  have hR : s (r .R) = [] := e _ (by decide)
  have hT : s (r .T) = [] := e _ (by decide)
  have hA : s (r .A) = [] := e _ (by decide)
  have hAcc : s (r .Acc) = [] := e _ (by decide)
  have hD : s (r .D) = [] := e _ (by decide)
  have hS1 : s (r .S1) = [] := e _ (by decide)
  have hS2 : s (r .S2) = [] := e _ (by decide)
  have hG : s (r (.grid .G)) = [] := e _ (by decide)
  have hW : s (r .Wd) = [] := e _ (by decide)
  let s1 := s[r .R ↦ unary (types h)]
  let s2 := s1[r .Y ↦ unary (2*h+2)]
  let s3 := s2[r (.grid .G) ↦ unary (points h n)]
  let s4 := s3[r .Wd ↦ unary (width h n + 1)]
  have c1 : Runs (typesF r) s s1 (typesCost h) := typesF_exact hr hH hX hY hN' hR hT
  have c2 : Runs (slotsF r) s1 s2 (slotsCost h) :=
    slotsF_exact hr (by simp [s1,ne,hH]) (by simp [s1,ne,hY]) (by simp [s1,ne,hT])
  have c3 : Runs (pointsF r) s2 s3 (pointSizeTicks (types h) (2*h+2) n) :=
    pointsF_exact hr (by simp [s2,s1,ne]) (by simp [s2]) (by simp [s2,s1,ne,hNv])
      (by simp [s2,s1,ne,hA]) (by simp [s2,s1,ne,hAcc]) (by simp [s2,s1,ne,hD])
      (by simp [s2,s1,ne,hX]) (by simp [s2,s1,ne,hS1]) (by simp [s2,s1,ne,hS2])
      (by simp [s2,s1,ne,hN']) (by simp [s2,s1,ne,hG]) (by simp [s2,s1,ne,hT])
  have c4 : Runs (widthF r) s3 s4 (widthCost (types h) (2*h+2) (points h n)) :=
    widthF_exact hr (by simp [s3,s2,s1,ne]) (by simp [s3,s2,ne]) (by simp [s3])
      (by simp [s3,s2,s1,ne,hX]) (by simp [s3,s2,s1,ne,hN']) (by simp [s3,s2,s1,ne,hW])
      (by simp [s3,s2,s1,ne,hT])
  have c5 : Runs (dropAll (r .Y)) s4 (s4[r .Y ↦ []]) (2*h+3) :=
    dropU_exact (by simp [s4,s3,s2,ne])
  have c6 : Runs (dropAll (r .R)) (s4[r .Y ↦ []]) (s4[r .Y ↦ []][r .R ↦ []]) (types h+1) :=
    dropU_exact (by simp [s4,s3,s2,s1,ne])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).congr ?_
    (by unfold sizesTicks sizeCharge; omega)
  funext k
  simp only [s4,s3,s2,s1]
  chain_at k [r .Y,r .R,r .Wd,r (.grid .G)]

theorem sizes_runs (hr : Function.Injective r) {h n : ℕ} {s : Store K} (hs : Input r h n s) :
    RunsLE (sizes r) s
      (s[r (.grid .G) ↦ unary (points h n)][r .Wd ↦ unary (width h n + 1)]) (sizesCost h n) :=
  (sizes_exact hr hs).le (sizesTicks_le h n)

theorem start_of_sizes (hr : Function.Injective r) {h n : ℕ} {s : Store K}
    (hs : Input r h n s) :
    Start r h (width h n) (points h n)
      (s[r (.grid .G) ↦ unary (points h n)][r .Wd ↦ unary (width h n + 1)]) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  refine ⟨by simp [ne,hs.core],by simp,by simp [ne],?_⟩
  intro x hx
  have h1 : x ≠ .Wd := fun e => hx (by simp [e])
  have h2 : x ≠ .grid .G := fun e => hx (by simp [e])
  rw [Function.update_of_ne (ne h1),Function.update_of_ne (ne h2)]
  exact hs.empty x (fun m => hx (by simp only [List.mem_cons] at m ⊢; tauto))

/-- A bound on the grid filter of a core order's term from its length and the number of
labels. -/
def gridOfCost (h n : ℕ) : ℕ := sizesCost h n + gridMaskCost (width h n) h (points h n)

section Fixed
open CoMoMRecursiveEvaluator CoMoMGenericMinors
variable {V : Type} [Fintype V]

/-- From the length of a core order `c` and the number of labels, the flow leaves on
`Mask` the membership bits of the grid that `Exec.fixed c` interpolates on. -/
theorem gridOf_fixed (hr : Function.Injective r) (c : List V) {s : Store K}
    (hs : Input r c.length (Fintype.card V) s) :
    RunsLE (gridOf r) s
      (s[r (.grid .G) ↦ unary (points c.length (Fintype.card V))]
        [r .Wd ↦ unary (width c.length (Fintype.card V) + 1)]
        [r .Qc ↦ unary (2*c.length+2)][r .Pc ↦ unary (c.length*(c.length+3))]
        [r .Dt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3))
          (width c.length (Fintype.card V)) (Grid.acceptZ c.length)).flatten]
        [r .Bt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3))
          (width c.length (Fintype.card V)) Grid.powerZ).flatten]
        [r (.grid .Mask) ↦ ((List.range (points c.length (Fintype.card V))).map fun j : ℕ =>
          decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
            (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
            (Fintype.card V))).reverse])
      (gridOfCost c.length (Fintype.card V)) :=
  (sizes_runs hr hs).seq (gridMask_fixed hr c rfl (width_ok _ _) (start_of_sizes hr hs))

end Fixed

end HasseCounting.Stack.Layout
