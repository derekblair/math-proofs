import HasseFlow

/-! Unary numbers and lists of unary numbers as flows. A list of natural
numbers lies on one stack, each number as a run of true bits followed by
a false separator. Every operation names its stacks, requires them to be
distinct and changes no other stack. Costs are exact. -/
namespace HasseCounting.Stack

/-- Each number is a run of true bits closed by a false separator. -/
def ulist : List ℕ → List Bool
  | [] => []
  | a :: l => unary a ++ false :: ulist l

@[simp] theorem ulist_nil : ulist [] = [] := rfl
@[simp] theorem ulist_cons (a : ℕ) (l : List ℕ) : ulist (a :: l) = unary a ++ false :: ulist l := rfl

@[simp] theorem unary_zero : unary 0 = [] := rfl
@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate
@[simp] theorem reverse_unary (n : ℕ) : (unary n).reverse = unary n := List.reverse_replicate ..

theorem unary_add (a b : ℕ) : unary (a+b) = unary a ++ unary b := List.replicate_add ..

@[simp] theorem unary_append_true (a : ℕ) (l : List Bool) :
    unary a ++ true :: l = true :: (unary a ++ l) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [unary_succ,List.cons_append,ih,List.cons_append]

theorem ulist_append (l m : List ℕ) : ulist (l ++ m) = ulist l ++ ulist m := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem length_ulist (l : List ℕ) : (ulist l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem ulist_replicate_zero (T : ℕ) : ulist (List.replicate T 0) = List.replicate T false := by
  induction T with
  | zero => rfl
  | succ T ih => simp [List.replicate_succ,ih]

theorem ulist_ne_nil {l : List ℕ} (h : l ≠ []) : ulist l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Close a store equation by cases on the stack. -/
macro "store_eq" : tactic =>
  `(tactic| (funext k; simp only [Function.update_apply]; split_ifs <;> simp_all))

/-! ### Single transitions -/

/-- Push one bit. -/
def put (A : K) (b : Bool) : Flow K := .step (.put A b (.jump ()))

/-- Pop one bit and forget it. -/
def drop (A : K) : Flow K := .step (.take A fun _ => .jump ())

theorem put_runs (A : K) (b : Bool) (s : Store K) : Runs (put A b) s (s[A ↦ b :: s A]) 1 :=
  .step rfl

theorem drop_runs (A : K) (s : Store K) : Runs (drop A) s (s[A ↦ (s A).tail]) 1 :=
  .step rfl

/-! ### Moving runs and whole stacks -/

def runCode (A B : K) : Code K Bool := .take A fun
  | some true => .put B true (.jump true)
  | _ => .jump false

/-- Move the leading unary run of `A` onto `B` and drop its separator. -/
def moveRun (A B : K) : Flow K := .loop (runCode A B) .nop

theorem moveRun_runs {A B : K} (hAB : A ≠ B) {s : Store K} {a : ℕ} {r : List Bool}
    (hA : s A = unary a ++ false :: r) :
    Runs (moveRun A B) s (s[A ↦ r][B ↦ unary a ++ s B]) (a+1) := by
  induction a generalizing s with
  | zero =>
    refine (Runs.exit (p := .nop) (t := s[A ↦ r]) ?_).congr ?_ rfl
    · simp [runCode,execute,hA]
    · store_eq
  | succ a ih =>
    have e : execute (runCode A B) s = (some true,s[A ↦ unary a ++ false :: r][B ↦ true :: s B]) := by
      simp only [runCode,execute,hA,unary_succ,List.cons_append,List.head?_cons,List.tail_cons]
      congr 1
      store_eq
    have g := ih (s := s[A ↦ unary a ++ false :: r][B ↦ true :: s B]) (by simp [Function.update_of_ne hAB])
    refine (Runs.again e Runs.nop g).congr ?_ (by omega)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [unary_succ]

def allCode (A B : K) : Code K Bool := .take A fun
  | some b => .put B b (.jump true)
  | none => .jump false

/-- Move every bit of `A` onto `B`, reversing their order. -/
def moveAll (A B : K) : Flow K := .loop (allCode A B) .nop

theorem moveAll_eq {A B : K} (hAB : A ≠ B) (x : List Bool) {s : Store K} (hA : s A = x) :
    Runs (moveAll A B) s (s[A ↦ []][B ↦ x.reverse ++ s B]) (x.length+1) := by
  induction x generalizing s with
  | nil =>
    refine (Runs.exit (p := .nop) (t := s[A ↦ []]) ?_).congr ?_ rfl
    · simp [allCode,execute,hA]
    · store_eq
  | cons b x ih =>
    have e : execute (allCode A B) s = (some true,s[A ↦ x][B ↦ b :: s B]) := by
      simp only [allCode,execute,hA,List.head?_cons,List.tail_cons]
      congr 1
      store_eq
    have g := ih (s := s[A ↦ x][B ↦ b :: s B]) (by simp [Function.update_of_ne hAB])
    refine (Runs.again e Runs.nop g).congr ?_ (by simp only [List.length_cons]; omega)
    store_eq

theorem moveAll_runs {A B : K} (hAB : A ≠ B) (s : Store K) :
    Runs (moveAll A B) s (s[A ↦ []][B ↦ (s A).reverse ++ s B]) ((s A).length+1) :=
  moveAll_eq hAB (s A) rfl

def forkCode (A B C : K) : Code K Bool := .take A fun
  | some b => .put B b (.put C b (.jump true))
  | none => .jump false

/-- Move every bit of `A` onto both `B` and `C`. -/
def forkAll (A B C : K) : Flow K := .loop (forkCode A B C) .nop

theorem forkAll_eq {A B C : K} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (x : List Bool)
    {s : Store K} (hA : s A = x) :
    Runs (forkAll A B C) s
      (s[A ↦ []][B ↦ x.reverse ++ s B][C ↦ x.reverse ++ s C]) (x.length+1) := by
  induction x generalizing s with
  | nil =>
    refine (Runs.exit (p := .nop) (t := s[A ↦ []]) ?_).congr ?_ rfl
    · simp [forkCode,execute,hA]
    · store_eq
  | cons b x ih =>
    have e : execute (forkCode A B C) s = (some true,s[A ↦ x][B ↦ b :: s B][C ↦ b :: s C]) := by
      simp only [forkCode,execute,hA,List.head?_cons,List.tail_cons]
      congr 1
      store_eq
    have g := ih (s := s[A ↦ x][B ↦ b :: s B][C ↦ b :: s C])
      (by simp [Function.update_of_ne hAB,Function.update_of_ne hAC])
    refine (Runs.again e Runs.nop g).congr ?_ (by simp only [List.length_cons]; omega)
    store_eq

/-! ### Runs as list elements -/

/-- Move the leading run of `A` onto `B` as a list element, through the empty `T`. -/
def transferRun (A B T : K) : Flow K := .seq (moveRun A T) (.seq (put B false) (moveAll T B))

theorem transferRun_runs {A B T : K} (hAB : A ≠ B) (hAT : A ≠ T) (hBT : B ≠ T)
    {s : Store K} {a : ℕ} {r : List Bool}
    (hA : s A = unary a ++ false :: r) (hT : s T = []) :
    Runs (transferRun A B T) s (s[A ↦ r][B ↦ unary a ++ false :: s B]) (2*a+3) := by
  refine ((moveRun_runs hAT hA).seq ((put_runs B false _).seq (moveAll_runs hBT.symm _))).congr
    ?_ (by simp [Function.update_apply,hBT.symm,hT]; omega)
  store_eq

theorem transferRun_avoids {A B T Z : K} (hA : A ≠ Z) (hB : B ≠ Z) (hT : T ≠ Z) :
    (transferRun A B T).Avoids Z := by
  simp [transferRun,moveRun,moveAll,put,runCode,allCode,Flow.Avoids,Code.avoids,hA,hB,hT]

/-- Copy the leading run of `C` onto `X` as a bare unary number. -/
def peekRun (C X T : K) : Flow K := .seq (moveRun C T) (.seq (put C false) (forkAll T C X))

theorem peekRun_runs {C X T : K} (hCX : C ≠ X) (hCT : C ≠ T) (hXT : X ≠ T)
    {s : Store K} {a : ℕ} {r : List Bool}
    (hC : s C = unary a ++ false :: r) (hT : s T = []) :
    Runs (peekRun C X T) s (s[X ↦ unary a ++ s X]) (2*a+3) := by
  refine ((moveRun_runs hCT hC).seq ((put_runs C false _).seq
    (forkAll_eq hCT.symm hXT.symm hCX (unary a) ?_))).congr ?_ (by simp; omega)
  · simp [Function.update_apply,hCT.symm,hT]
  · funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-- Copy all of `X` onto `Y` through the empty `T`, restoring `X`. -/
def copyAll (X Y T : K) : Flow K := .seq (forkAll X T Y) (moveAll T X)

theorem copyAll_runs {X Y T : K} (hXY : X ≠ Y) (hXT : X ≠ T) (hYT : Y ≠ T)
    {s : Store K} (hT : s T = []) :
    Runs (copyAll X Y T) s (s[Y ↦ (s X).reverse ++ s Y]) (2*(s X).length+2) := by
  refine ((forkAll_eq hXT hXY hYT.symm (s X) rfl).seq (moveAll_runs hXT.symm _)).congr ?_
    (by simp [hYT.symm,hT]; omega)
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Pop a run with its separator. -/
def dropRunCode (A : K) : Code K Bool := .take A fun
  | some true => .jump true
  | _ => .jump false

def dropRun (A : K) : Flow K := .loop (dropRunCode A) .nop

theorem dropRun_runs {A : K} {s : Store K} {a : ℕ} {r : List Bool}
    (hA : s A = unary a ++ false :: r) : Runs (dropRun A) s (s[A ↦ r]) (a+1) := by
  induction a generalizing s with
  | zero =>
    exact Runs.exit (by simp [dropRunCode,execute,hA])
  | succ a ih =>
    have e : execute (dropRunCode A) s = (some true,s[A ↦ unary a ++ false :: r]) := by
      simp [dropRunCode,execute,hA,unary_succ]
    refine (Runs.again e Runs.nop (ih (s := s[A ↦ unary a ++ false :: r]) (by simp))).congr
      (by simp) (by omega)

/-- Empty a stack. -/
def dropAllCode (A : K) : Code K Bool := .take A fun
  | some _ => .jump true
  | none => .jump false

def dropAll (A : K) : Flow K := .loop (dropAllCode A) .nop

theorem dropAll_eq {A : K} (x : List Bool) {s : Store K} (hA : s A = x) :
    Runs (dropAll A) s (s[A ↦ []]) (x.length+1) := by
  induction x generalizing s with
  | nil =>
    refine (Runs.exit (by simp [dropAllCode,execute,hA])).congr rfl rfl
  | cons b x ih =>
    have e : execute (dropAllCode A) s = (some true,s[A ↦ x]) := by
      simp [dropAllCode,execute,hA]
    refine (Runs.again e Runs.nop (ih (s := s[A ↦ x]) (by simp))).congr (by simp)
      (by simp only [List.length_cons]; omega)

/-! ### Comparing two unary numbers -/

/-- Pop both numbers in lockstep. On the first empty stack push back the bit
taken from the other one and record `res` of the comparison on `R`. -/
def cmpCode (X Y X' Y' R : K) (res : Ordering → Bool) : Code K Bool := .take X fun
  | some _ => .take Y fun
    | some _ => .put X' true (.put Y' true (.jump true))
    | none => .put X true (.put R (res .gt) (.jump false))
  | none => .take Y fun
    | some _ => .put Y true (.put R (res .lt) (.jump false))
    | none => .put R (res .eq) (.jump false)

/-- Compare the unary numbers on `X` and `Y`, restore both and push the
verdict `res (compare x y)` on `R`. -/
def cmpFlow (X Y X' Y' R : K) (res : Ordering → Bool) : Flow K :=
  .seq (.loop (cmpCode X Y X' Y' R res) .nop) (.seq (moveAll X' X) (moveAll Y' Y))

/-- Distinct stacks for a comparison. -/
structure CmpRegs (X Y X' Y' R : K) : Prop where
  xy : X ≠ Y
  xx : X ≠ X'
  xy' : X ≠ Y'
  xr : X ≠ R
  yx : Y ≠ X'
  yy : Y ≠ Y'
  yr : Y ≠ R
  x'y' : X' ≠ Y'
  x'r : X' ≠ R
  y'r : Y' ≠ R

theorem cmp_loop {X Y X' Y' R : K} (h : CmpRegs X Y X' Y' R) (res : Ordering → Bool)
    (x y : ℕ) {s : Store K} (hX : s X = unary x) (hY : s Y = unary y) :
    Runs (.loop (cmpCode X Y X' Y' R res) .nop) s
      (s[X ↦ unary (x - min x y)][Y ↦ unary (y - min x y)][X' ↦ unary (min x y) ++ s X']
        [Y' ↦ unary (min x y) ++ s Y'][R ↦ res (compare x y) :: s R]) (min x y + 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  induction x generalizing y s with
  | zero =>
    cases y with
    | zero =>
      refine (Runs.exit (t := s[X ↦ []][Y ↦ []][R ↦ res .eq :: s R]) ?_).congr ?_ (by simp)
      · simp [cmpCode,execute, *]
      · funext k
        simp only [Function.update_apply]
        split_ifs <;> simp_all
    | succ y =>
      refine (Runs.exit (t := s[X ↦ []][Y ↦ unary (y+1)][R ↦ res .lt :: s R]) ?_).congr ?_
        (by simp)
      · simp [cmpCode,execute,unary_succ, *]
      · have c : compare 0 (y+1) = .lt := by simp [compare,compareOfLessAndEq]
        funext k
        simp only [Function.update_apply,c]
        split_ifs <;> simp_all
  | succ x ih =>
    cases y with
    | zero =>
      refine (Runs.exit (t := s[X ↦ unary (x+1)][Y ↦ []][R ↦ res .gt :: s R]) ?_).congr ?_
        (by simp)
      · simp [cmpCode,execute,unary_succ, *]
        store_eq
      · have c : compare (x+1) 0 = .gt := by simp [compare,compareOfLessAndEq]
        funext k
        simp only [Function.update_apply,c]
        split_ifs <;> simp_all
    | succ y =>
      have e : execute (cmpCode X Y X' Y' R res) s =
          (some true,s[X ↦ unary x][Y ↦ unary y][X' ↦ true :: s X'][Y' ↦ true :: s Y']) := by
        simp [cmpCode,execute,unary_succ, *]
      have g := ih y (s := s[X ↦ unary x][Y ↦ unary y][X' ↦ true :: s X'][Y' ↦ true :: s Y'])
        (by simp [*]) (by simp [*])
      refine (Runs.again e Runs.nop g).congr ?_ (by simp only [Nat.succ_min_succ]; omega)
      have m : min (x+1) (y+1) = min x y + 1 := Nat.succ_min_succ x y
      have c : compare (x+1) (y+1) = compare x y := by
        simp [compare,compareOfLessAndEq]
      funext k
      simp only [Function.update_apply,m,c]
      split_ifs <;> simp_all [unary_succ,show x+1 - (min x y + 1) = x - min x y by omega,
        show y+1 - (min x y + 1) = y - min x y by omega]

theorem cmpFlow_runs {X Y X' Y' R : K} (h : CmpRegs X Y X' Y' R) (res : Ordering → Bool)
    {x y : ℕ} {s : Store K} (hX : s X = unary x) (hY : s Y = unary y)
    (hX' : s X' = []) (hY' : s Y' = []) :
    Runs (cmpFlow X Y X' Y' R res) s (s[R ↦ res (compare x y) :: s R]) (3*min x y+3) := by
  refine ((cmp_loop h res x y hX hY).seq ((moveAll_runs h.xx.symm _).seq
    (moveAll_runs h.yy.symm _))).congr ?_ ?_
  · obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
    add_symm_ne
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [← unary_add]
  · obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
    add_symm_ne
    simp [*]
    omega

/-! ### Repetition -/

def timesCode (I I' : K) : Code K Bool := .take I fun
  | some _ => .put I' true (.jump true)
  | none => .jump false

/-- Run `p` once per cell of the unary counter `I`, restoring `I` through `I'`. -/
def times (I I' : K) (p : Flow K) : Flow K := .seq (.loop (timesCode I I') p) (moveAll I' I)

theorem times_runs {I I' : K} (hII : I ≠ I') {p : Flow K} (hp : p.Avoids I) (hp' : p.Avoids I')
    (i : ℕ) (S : ℕ → Store K) (c : ℕ → ℕ) (body : ∀ j < i, Runs p (S j) (S (j+1)) (c j)) :
    Runs (times I I' p) ((S 0)[I ↦ unary i][I' ↦ []]) ((S i)[I ↦ unary i][I' ↦ []])
      ((Finset.range i).sum (fun j => c j + 1) + 1 + (i+1)) := by
  let P : ℕ → Store K := fun j => (S j)[I ↦ unary (i-j)][I' ↦ unary j]
  let Q : ℕ → Store K := fun j => (S j)[I ↦ unary (i-j-1)][I' ↦ unary (j+1)]
  have loop := Runs.loop_of (c := timesCode I I') (p := p) i P Q c (T := P i) ?_ ?_ ?_
  · have h0 : P 0 = (S 0)[I ↦ unary i][I' ↦ []] := by simp [P]
    rw [h0] at loop
    refine (loop.seq (moveAll_runs hII.symm _)).congr ?_ ?_
    · funext k
      simp only [P,Function.update_apply]
      split_ifs <;> simp_all
    · simp [P]
  · intro j hj
    have e : unary (i-j) = true :: unary (i-j-1) := by
      rw [show i-j = (i-j-1)+1 by omega]; rfl
    simp only [timesCode,execute,P,Function.update_of_ne hII,Function.update_self,e,
      List.head?_cons,List.tail_cons]
    congr 1
    funext k
    simp only [Q,Function.update_apply]
    split_ifs <;> simp_all [unary_succ]
  · intro j hj
    have a := ((body j hj).frame hp (unary (i-j-1))).1
    have b := (a.frame hp' (unary (j+1))).1
    simpa [P,Q,show i-(j+1) = i-j-1 by omega] using b
  · simp [timesCode,execute,P,Function.update_of_ne hII]

theorem times_runsLE {I I' : K} (hII : I ≠ I') {p : Flow K} (hp : p.Avoids I)
    (hp' : p.Avoids I') (i : ℕ) (S : ℕ → Store K) (b : ℕ)
    (body : ∀ j < i, RunsLE p (S j) (S (j+1)) b) :
    RunsLE (times I I' p) ((S 0)[I ↦ unary i][I' ↦ []]) ((S i)[I ↦ unary i][I' ↦ []])
      (i*(b+1)+i+2) := by
  classical
  choose c hc hr using body
  let f : ℕ → ℕ := fun j => if h : j < i then c j h else 0
  have r := times_runs hII hp hp' i S f (fun j hj => by simpa [f,hj] using hr j hj)
  refine ⟨_,?_,r⟩
  have : (Finset.range i).sum (fun j => f j + 1) ≤ (Finset.range i).sum (fun _ => b + 1) :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      simp only [f,hj',dite_true]
      exact Nat.add_le_add_right (hc j hj') 1
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
  omega

/-! ### Whole lists -/

def peekCode (A : K) : Code K Bool := .take A fun
  | some b => .put A b (.jump true)
  | none => .jump false

/-- Move every element of the list on `A` onto `B`, reversing their order. -/
def transferAll (A B T : K) : Flow K := .loop (peekCode A) (transferRun A B T)

theorem transferAll_runs {A B T : K} (hAB : A ≠ B) (hAT : A ≠ T) (hBT : B ≠ T)
    (l : List ℕ) {s : Store K} (hA : s A = ulist l) (hT : s T = []) :
    Runs (transferAll A B T) s (s[A ↦ []][B ↦ ulist l.reverse ++ s B])
      ((l.map fun a => 2*a+4).sum + 1) := by
  induction l generalizing s with
  | nil =>
    refine (Runs.exit (t := s) (by simp [peekCode,execute,hA])).congr ?_ (by simp)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | cons a l ih =>
    have e : execute (peekCode A) s = (some true,s) := by
      cases a with
      | zero => simp [peekCode,execute,hA]
      | succ a => simp [peekCode,execute,hA,unary_succ]
    have t := transferRun_runs hAB hAT hBT (s := s) (a := a) (r := ulist l) (by simpa using hA) hT
    have g := ih (s := s[A ↦ ulist l][B ↦ unary a ++ false :: s B])
      (by simp [hAB]) (by simp [hAT.symm,hBT.symm,hT])
    refine (Runs.again e t g).congr ?_ (by simp; omega)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [ulist_append]

/-- Copy element `i` of the list on `C` onto `X` as a bare unary number. The
index on `I` and the list are restored; `C'`, `I'` and `T` are scratch. -/
def nth (C I X C' I' T : K) : Flow K :=
  .seq (times I I' (transferRun C C' T)) (.seq (peekRun C X T) (times I I' (transferRun C' C T)))

/-- Distinct stacks for an indexed read. -/
structure NthRegs (C I X C' I' T : K) : Prop where
  ci : C ≠ I
  cx : C ≠ X
  cc : C ≠ C'
  ci' : C ≠ I'
  ct : C ≠ T
  ix : I ≠ X
  ic : I ≠ C'
  ii : I ≠ I'
  it : I ≠ T
  xc : X ≠ C'
  xi : X ≠ I'
  xt : X ≠ T
  ci2 : C' ≠ I'
  ct2 : C' ≠ T
  it2 : I' ≠ T

theorem ulist_take_succ (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    ulist (l.take (j+1)).reverse = unary l[j] ++ false :: ulist (l.take j).reverse := by
  rw [List.take_add_one,List.getElem?_eq_getElem hj,Option.toList_some,List.reverse_append,
    List.reverse_singleton,List.singleton_append,ulist_cons]

theorem ulist_drop (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    ulist (l.drop j) = unary l[j] ++ false :: ulist (l.drop (j+1)) := by
  rw [List.drop_eq_getElem_cons hj,ulist_cons]

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum :=
  List.le_sum_of_mem h

/-- Only the prefix crosses the counter. Each of the i transfers costs
twice the run length plus three, with two more steps for the counters. -/
def seekTicks (l : List ℕ) (i : ℕ) := 2*(l.take i).sum + 5*i + 2

theorem seekTicks_le (l : List ℕ) (i : ℕ) :
    seekTicks l i ≤ i*(2*l.sum+3+1)+i+2 := by
  by_cases h : i = 0
  · simp [seekTicks,h]
  have small := (List.take_sublist i l).sum_le_sum (fun _ _ => Nat.zero_le _)
  have scale := Nat.le_mul_of_pos_left (2*l.sum) (show 0 < i by omega)
  unfold seekTicks
  rw [Nat.mul_add,Nat.mul_add]
  omega

private theorem seekTicks_eq (l : List ℕ) (i : ℕ) (hi : i ≤ l.length) :
    (∑ j ∈ Finset.range i, (2*l[j]?.getD 0+3+1)) + 1 + (i+1) = seekTicks l i := by
  unfold seekTicks
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < l.length := hi
    have step := ih h.le
    rw [Finset.sum_range_succ,List.take_add_one,List.getElem?_eq_getElem h,
      Option.toList_some,List.sum_append,List.sum_singleton]
    simp only [Option.getD_some]
    omega

/-- Move the first `i` entries of the unary list on `C` onto `C'`, reversed, by
one transfer per cell of the unary counter on `I`. -/
theorem seek_exact {C C' I I' T : K} (h : [C,C',I,I',T].Nodup) (l : List ℕ) (i : ℕ)
    (hi : i ≤ l.length) (rest x : List Bool) {s : Store K} (hC : s C = ulist l ++ rest)
    (hC' : s C' = x) (hT : s T = []) :
    Runs (times I I' (transferRun C C' T)) (s[I ↦ unary i][I' ↦ []])
      (s[C ↦ ulist (l.drop i) ++ rest][C' ↦ ulist (l.take i).reverse ++ x][I ↦ unary i][I' ↦ []])
      (seekTicks l i) := by
  have h' := h
  nodup_ne h'
  let S : ℕ → Store K := fun j =>
    s[C ↦ ulist (l.drop j) ++ rest][C' ↦ ulist (l.take j).reverse ++ x]
  have go : ∀ j < i, Runs (transferRun C C' T) (S j) (S (j+1)) (2*l[j]?.getD 0+3) := by
    intro j hj
    have hj' : j < l.length := by omega
    have hc : (S j) C = unary l[j] ++ false :: (ulist (l.drop (j+1)) ++ rest) := by
      simp only [S,Function.update_of_ne ‹C ≠ C'›,Function.update_self]
      rw [ulist_drop l j hj',List.append_assoc,List.cons_append]
    have ht : (S j) T = [] := by simp [S, *]
    rw [List.getElem?_eq_getElem hj']
    refine (transferRun_runs ‹C ≠ C'› ‹C ≠ T› ‹C' ≠ T› (s := S j) (a := l[j])
      (r := ulist (l.drop (j+1)) ++ rest) hc ht).congr ?_ rfl
    clear hc ht
    simp only [S]
    rw [ulist_take_succ l j hj']
    funext k
    chain_at k [C',C]
  have r := times_runs ‹I ≠ I'› (transferRun_avoids (Z := I) ‹_› ‹_› ‹_›)
    (transferRun_avoids (Z := I') ‹_› ‹_› ‹_›) i S (fun j => 2*l[j]?.getD 0+3) go
  have start : (S 0)[I ↦ unary i][I' ↦ []] = s[I ↦ unary i][I' ↦ []] := by
    simp only [S,List.drop_zero,List.take_zero,List.reverse_nil,ulist_nil,List.nil_append]
    funext k
    chain_at k [I',I,C',C]
  rw [start,seekTicks_eq l i hi] at r
  exact r

theorem seek_runs {C C' I I' T : K} (h : [C,C',I,I',T].Nodup) (l : List ℕ) (i : ℕ)
    (hi : i ≤ l.length) (rest x : List Bool) {s : Store K} (hC : s C = ulist l ++ rest)
    (hC' : s C' = x) (hT : s T = []) :
    RunsLE (times I I' (transferRun C C' T)) (s[I ↦ unary i][I' ↦ []])
      (s[C ↦ ulist (l.drop i) ++ rest][C' ↦ ulist (l.take i).reverse ++ x][I ↦ unary i][I' ↦ []])
      (i*(2*l.sum+3+1)+i+2) := by
  exact (seek_exact h l i hi rest x hC hC' hT).le (seekTicks_le l i)

theorem nth_exact {C I X C' I' T : K} (h : NthRegs C I X C' I' T) (l : List ℕ) (i : ℕ)
    (hi : i < l.length) {s : Store K} (hC : s C = ulist l) (hI : s I = unary i)
    (hC' : s C' = []) (hI' : s I' = []) (hT : s T = []) :
    Runs (nth C I X C' I' T) s (s[X ↦ unary l[i] ++ s X])
      (2*seekTicks l i + (2*l[i]+3)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  -- move the entries before `i` aside
  have r1 := seek_exact (C := C) (C' := C') (I := I) (I' := I') (T := T) (by nodup_intro) l i
    hi.le (rest := []) (x := []) (s := s) (by simp [hC]) hC' hT
  have s0 : s[I ↦ unary i][I' ↦ []] = s := by
    funext k
    chain_at k [I',I]
  rw [s0,List.append_nil,List.append_nil] at r1
  -- read the entry now on top
  let s1 := s[C ↦ ulist (l.drop i)][C' ↦ ulist (l.take i).reverse][I ↦ unary i][I' ↦ []]
  have hc : s1 C = unary l[i] ++ false :: ulist (l.drop (i+1)) := by
    simp only [s1,Function.update_apply,‹C ≠ I'›,‹C ≠ I›,‹C ≠ C'›,ite_false,ite_true]
    rw [ulist_drop l i hi]
  have r2 := peekRun_runs (C := C) (X := X) (T := T) ‹_› ‹_› ‹_› (s := s1) hc
    (by simp [s1, *])
  -- move them back
  have hn : [C',C,I,I',T].Nodup := by nodup_intro
  have r3 := seek_exact hn (l.take i).reverse i (by simp; omega) (rest := [])
    (x := ulist (l.drop i)) (s := s1[X ↦ unary l[i] ++ s1 X]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
  have e1 : ((l.take i).reverse.take i).reverse = l.take i := by
    rw [List.take_of_length_le (by simp),List.reverse_reverse]
  have e2 : (l.take i).reverse.drop i = [] := List.drop_of_length_le (by simp)
  have s2 : (s1[X ↦ unary l[i] ++ s1 X])[I ↦ unary i][I' ↦ []] = s1[X ↦ unary l[i] ++ s1 X] := by
    simp only [s1]
    funext k
    chain_at k [I',I,X]
  rw [e1,e2,← ulist_append,List.take_append_drop,ulist_nil,List.nil_append,s2] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ ?_
  · clear r1 r2 r3
    simp only [s1]
    funext k
    chain_at k [I',I,C',C,X]
  · have back : seekTicks (l.take i).reverse i = seekTicks l i := by
      unfold seekTicks
      rw [List.take_of_length_le (show (l.take i).reverse.length ≤ i by simp), List.sum_reverse]
    rw [back]
    omega

theorem nth_runs {C I X C' I' T : K} (h : NthRegs C I X C' I' T) (l : List ℕ) (i : ℕ)
    (hi : i < l.length) {s : Store K} (hC : s C = ulist l) (hI : s I = unary i)
    (hC' : s C' = []) (hI' : s I' = []) (hT : s T = []) :
    RunsLE (nth C I X C' I' T) s (s[X ↦ unary l[i] ++ s X])
      (2*(i*(2*l.sum+3+1)+i+2) + (2*l.sum+3)) := by
  refine (nth_exact h l i hi hC hI hC' hI' hT).le ?_
  have prefixBound := seekTicks_le l i
  have cellBound := le_sum_of_mem (List.getElem_mem hi)
  omega

/-! ### Incrementing one entry -/

/-- Add one to entry `r`. -/
def bump (L : List ℕ) (r : ℕ) : List ℕ := L.modify r (· + 1)

theorem length_bump (L : List ℕ) (r : ℕ) : (bump L r).length = L.length := List.length_modify ..

theorem getElem_bump (L : List ℕ) (r j : ℕ) (hj : j < (bump L r).length) :
    (bump L r)[j] = L[j]'(by rwa [length_bump] at hj) + if r = j then 1 else 0 :=
  (List.getElem_modify (· + 1) r L j hj).trans (by split <;> rfl)

theorem sum_bump {L : List ℕ} {t : ℕ} (ht : t < L.length) : (bump L t).sum = L.sum + 1 := by
  have e : L = L.take t ++ L[t] :: L.drop (t+1) := by
    rw [← List.drop_eq_getElem_cons ht,List.take_append_drop]
  rw [bump,List.modify_eq_take_cons_drop ht]
  conv_rhs => rw [e]
  simp only [List.sum_append,List.sum_cons]
  omega

/-- Add one to the entry of the unary list on `Cn` whose position is on `N`, and clear `N`. -/
def bumpFlow (Cn Cn' N N' T : K) : Flow K :=
  .seq (times N N' (transferRun Cn Cn' T)) (.seq (put Cn true)
    (.seq (times N N' (transferRun Cn' Cn T)) (dropAll N)))

theorem bumpFlow_exact {Cn Cn' N N' T : K} (h : [Cn,Cn',N,N',T].Nodup) (L : List ℕ) (t : ℕ)
    (ht : t < L.length) {s : Store K} (hC : s Cn = ulist L) (hC' : s Cn' = [])
    (hN : s N = unary t) (hN' : s N' = []) (hT : s T = []) :
    Runs (bumpFlow Cn Cn' N N' T) s (s[Cn ↦ ulist (bump L t)][N ↦ []])
      (2*seekTicks L t + t + 2) := by
  have h' := h
  nodup_ne h'
  have r1 := seek_exact (C := Cn) (C' := Cn') (I := N) (I' := N') (T := T) (by nodup_intro) L t
    ht.le (rest := []) (x := []) (s := s) (by simp [hC]) hC' hT
  have s0 : s[N ↦ unary t][N' ↦ []] = s := by
    funext k
    chain_at k [N',N]
  rw [s0,List.append_nil,List.append_nil] at r1
  let s1 := s[Cn ↦ ulist (L.drop t)][Cn' ↦ ulist (L.take t).reverse][N ↦ unary t][N' ↦ []]
  have r2 := put_runs Cn true s1
  have e : true :: s1 Cn = ulist ((L[t]+1) :: L.drop (t+1)) := by
    simp [s1,ulist_drop L t ht,unary_succ, *]
  rw [e] at r2
  have r3 := seek_exact (C := Cn') (C' := Cn) (I := N) (I' := N') (T := T) (by nodup_intro)
    (L.take t).reverse t (by simp [ht.le]) (rest := []) (x := ulist ((L[t]+1) :: L.drop (t+1)))
    (s := s1[Cn ↦ ulist ((L[t]+1) :: L.drop (t+1))]) (by simp [s1, *]) (by simp) (by simp [s1, *])
  have e1 : ((L.take t).reverse.take t).reverse = L.take t := by
    rw [List.take_of_length_le (by simp),List.reverse_reverse]
  have e2 : (L.take t).reverse.drop t = [] := List.drop_of_length_le (by simp)
  have s2 : (s1[Cn ↦ ulist ((L[t]+1) :: L.drop (t+1))])[N ↦ unary t][N' ↦ []] =
      s1[Cn ↦ ulist ((L[t]+1) :: L.drop (t+1))] := by
    simp only [s1]
    funext k
    chain_at k [N',N,Cn]
  have em : L.take t ++ (L[t]+1) :: L.drop (t+1) = bump L t :=
    (List.modify_eq_take_cons_drop ht).symm
  rw [e1,e2,← ulist_append,em,ulist_nil,List.nil_append,s2] at r3
  have r4 := dropAll_eq (A := N) (unary t) (s := (s1[Cn ↦ ulist ((L[t]+1) :: L.drop (t+1))])
    [Cn' ↦ []][Cn ↦ ulist (bump L t)][N ↦ unary t][N' ↦ []]) (by simp [s1, *])
  have clock : seekTicks (L.take t).reverse t = seekTicks L t := by
    unfold seekTicks
    rw [List.take_of_length_le (by simp : (L.take t).reverse.length ≤ t),List.sum_reverse]
  rw [clock] at r3
  refine (r1.seq (r2.seq (r3.seq r4))).congr ?_ ?_
  · clear r1 r2 r3 r4
    simp only [s1]
    funext k
    chain_at k [N,N',Cn,Cn']
  · simp only [length_unary]
    omega

theorem bumpFlow_runs {Cn Cn' N N' T : K} (h : [Cn,Cn',N,N',T].Nodup) (L : List ℕ) (t : ℕ)
    (ht : t < L.length) {s : Store K} (hC : s Cn = ulist L) (hC' : s Cn' = [])
    (hN : s N = unary t) (hN' : s N' = []) (hT : s T = []) :
    RunsLE (bumpFlow Cn Cn' N N' T) s (s[Cn ↦ ulist (bump L t)][N ↦ []])
      (2*(t*(2*L.sum+3+1)+t+2) + t + 2) := by
  exact (bumpFlow_exact h L t ht hC hC' hN hN' hT).le (by have := seekTicks_le L t; omega)

end HasseCounting.Stack
