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

theorem nth_runs {C I X C' I' T : K} (h : NthRegs C I X C' I' T) (l : List ℕ) (i : ℕ)
    (hi : i < l.length) {s : Store K} (hC : s C = ulist l) (hI : s I = unary i)
    (hC' : s C' = []) (hI' : s I' = []) (hT : s T = []) :
    RunsLE (nth C I X C' I' T) s (s[X ↦ unary l[i] ++ s X])
      (2*(i*(2*l.sum+3+1)+i+2) + (2*l.sum+3)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  let S : ℕ → Store K := fun j => s[C ↦ ulist (l.drop j)][C' ↦ ulist (l.take j).reverse]
  have go : ∀ j < i, RunsLE (transferRun C C' T) (S j) (S (j+1)) (2*l.sum+3) := by
    intro j hj
    have hj' : j < l.length := by omega
    have e : l.drop j = l[j] :: l.drop (j+1) := List.drop_eq_getElem_cons hj'
    have hc : (S j) C = unary l[j] ++ false :: ulist (l.drop (j+1)) := by
      show (s[C ↦ ulist (l.drop j)][C' ↦ ulist (l.take j).reverse]) C = _
      rw [Function.update_of_ne ‹C ≠ C'›,Function.update_self,e,ulist_cons]
    have ht : (S j) T = [] := by simp [S,‹T ≠ C›,‹T ≠ C'›,hT]
    refine ((transferRun_runs (by assumption) (by assumption) (by assumption) (s := S j)
      (a := l[j]) (r := ulist (l.drop (j+1))) hc ht).congr ?_ rfl).le
      (by have := le_sum_of_mem (List.getElem_mem hj'); omega)
    clear hc ht e
    simp only [S]
    rw [ulist_take_succ l j hj']
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have av1 := transferRun_avoids (Z := I) (A := C) (B := C') (T := T) (by assumption)
    (by assumption) (by assumption)
  have av2 := transferRun_avoids (Z := I') (A := C) (B := C') (T := T) (by assumption)
    (by assumption) (by assumption)
  have r1 := times_runsLE (by assumption) av1 av2 i S _ go
  have s0 : (S 0)[I ↦ unary i][I' ↦ []] = s := by
    funext k
    simp only [S,Function.update_apply]
    split_ifs <;> simp_all
  -- read the element now on top
  have hd : l.drop i = l[i] :: l.drop (i+1) := List.drop_eq_getElem_cons hi
  have hc : ((S i)[I ↦ unary i][I' ↦ []]) C = unary l[i] ++ false :: ulist (l.drop (i+1)) := by
    simp only [S,Function.update_apply,‹C ≠ I'›,‹C ≠ I›,‹C ≠ C'›,ite_false,ite_true]
    rw [hd,ulist_cons]
  have ht : ((S i)[I ↦ unary i][I' ↦ []]) T = [] := by
    simp [S,‹T ≠ C›,‹T ≠ C'›,‹T ≠ I›,‹T ≠ I'›,hT]
  have r2 := peekRun_runs (C := C) (X := X) (T := T) (by assumption) (by assumption)
    (by assumption) (s := (S i)[I ↦ unary i][I' ↦ []]) (a := l[i]) (r := ulist (l.drop (i+1)))
    hc ht
  clear hc ht hd
  -- move the skipped elements back
  let v := unary l[i] ++ s X
  let S' : ℕ → Store K := fun j =>
    s[X ↦ v][C ↦ ulist (l.drop (i-j))][C' ↦ ulist (l.take (i-j)).reverse]
  have back : ∀ j < i, RunsLE (transferRun C' C T) (S' j) (S' (j+1)) (2*l.sum+3) := by
    intro j hj
    obtain ⟨m,hm⟩ : ∃ m, i - j = m + 1 := ⟨i-j-1,by omega⟩
    have hm' : i - (j+1) = m := by omega
    have hj' : m < l.length := by omega
    have e : (l.take (m+1)).reverse = l[m] :: (l.take m).reverse := by
      rw [List.take_add_one,List.getElem?_eq_getElem hj']
      simp
    have hc' : (S' j) C' = unary l[m] ++ false :: ulist (l.take m).reverse := by
      simp only [S',hm,Function.update_self]
      rw [e,ulist_cons]
    have ht : (S' j) T = [] := by
      simp [S',‹T ≠ C›,‹T ≠ C'›,‹T ≠ X›,hT]
    refine ((transferRun_runs (by assumption) (by assumption) (by assumption) (s := S' j)
      (a := l[m]) (r := ulist (l.take m).reverse) hc' ht).congr ?_
      rfl).le (by have := le_sum_of_mem (List.getElem_mem hj'); omega)
    clear hc' ht e
    simp only [S',hm,hm']
    rw [ulist_drop l m hj']
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have av3 := transferRun_avoids (Z := I) (A := C') (B := C) (T := T) (by assumption)
    (by assumption) (by assumption)
  have av4 := transferRun_avoids (Z := I') (A := C') (B := C) (T := T) (by assumption)
    (by assumption) (by assumption)
  have r3 := times_runsLE (by assumption) av3 av4 i S' _ back
  have m1 : (S i)[I ↦ unary i][I' ↦ []][X ↦ unary l[i] ++ ((S i)[I ↦ unary i][I' ↦ []]) X] =
      (S' 0)[I ↦ unary i][I' ↦ []] := by
    funext k
    simp only [S,S',v,Function.update_apply]
    split_ifs <;> simp_all
  have m2 : (S' i)[I ↦ unary i][I' ↦ []] = s[X ↦ unary l[i] ++ s X] := by
    funext k
    simp only [S',v,Function.update_apply]
    split_ifs <;> simp_all
  obtain ⟨a1,b1,c1⟩ := r1.congr s0 rfl le_rfl
  obtain ⟨a3,b3,c3⟩ := r3.congr m1.symm m2 le_rfl
  refine ⟨a1+((2*l[i]+3)+a3),?_,.seq c1 (.seq r2 c3)⟩
  have := le_sum_of_mem (List.getElem_mem hi)
  omega

end HasseCounting.Stack
