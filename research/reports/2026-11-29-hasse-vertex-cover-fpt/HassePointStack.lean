import HassePointEvaluation

/-! Two slots and unit multiplicities, as in the empty-core round. -/
namespace HasseCounting.Stack.PointEval.Two
open Arith Routines

set_option backward.isDefEq.respectTransparency false in
inductive Reg
  | a | b | c | d | e | f | g
  | x | y | z | q | level | den | one | total | tmp | aux
  | left | right | save | base | nextX | nextY
  | source | idx | count | pairWidth | point | tab | samples | size
  deriving DecidableEq, Fintype

open Reg

def alu : Wiring Reg := ⟨a,b,c,d,e,f,g⟩

local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem cloneWord (A B : Reg) (h : [A,B,tmp,aux].Nodup)
    (w : ℕ) (i : ℤ) {v : Store Reg} (ha : v A = enc w i) (hb : v B = List.nil)
    (ht : v tmp = List.nil) (hu : v aux = List.nil) :
    Runs (copyWord A B tmp aux) v (v[B ↦ enc w i]) (3*w+3) := by
  exact (copyWord_runs h ht hu).congr (by rw [ha,hb,List.append_nil]) (by rw [ha,enc_length])

theorem eraseWord (A : Reg) (w : ℕ) (i : ℤ) {v : Store Reg} (ha : v A = enc w i) :
    Runs (dropAll A) v (v[A ↦ List.nil]) (w+1) :=
  (dropAll_eq _ ha).congr rfl (by rw [enc_length])

def dotFlow : Flow Reg :=
  .seq (copyWord x left tmp aux) <| .seq (copyWord y right tmp aux) <|
  .seq (mulByFlow alu z left tmp aux) <| .seq (mulByFlow alu q right tmp aux) <|
  addInto alu left right total tmp

def dotCost (w : ℕ) := 2*(3*w+3) + 2*(7*w+7+mulCost w) + (8*w+8)

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem dot_runs (w : ℕ) (i j p r : ℤ) {v : Store Reg}
    (hx : v x = enc w i) (hy : v y = enc w j) (hz : v z = enc w p) (hq : v q = enc w r)
    (hl : v left = List.nil) (hr : v right = List.nil) (ht : v tmp = List.nil) (hu : v aux = List.nil)
    (hb : v total = List.nil) (hc : alu.Clear v) :
    Runs dotFlow v (v[total ↦ enc w (i*p+j*r)]) (dotCost w) := by
  have h1 := cloneWord x left (by decide) w i hx hl ht hu
  have h2 := cloneWord y right (by decide) w j (v := v[left ↦ enc w i]) hy hr ht hu
  let s := v[left ↦ enc w i][right ↦ enc w j]
  have h3 := mulByFlow_runs alu (X := z) (Acc := left) (T := tmp) (T' := aux)
    (by decide) w i p (s := s) hz rfl ((hc.upd (by decide : left ∉ alu.list)).upd
      (by decide : right ∉ alu.list)) ht hu
  have h4 := mulByFlow_runs alu (X := q) (Acc := right) (T := tmp) (T' := aux)
    (by decide) w j r (s := s[left ↦ enc w (i*p)]) hq rfl
    (((hc.upd (by decide : left ∉ alu.list)).upd (by decide : right ∉ alu.list)).upd
      (by decide : left ∉ alu.list)) ht hu
  have h5 := addInto_runs alu (A := left) (B := right) (C := total) (T := tmp)
    (by decide) w (i*p) (j*r) (s := s[left ↦ enc w (i*p)][right ↦ enc w (j*r)]) rfl rfl
    ((((hc.upd (by decide : left ∉ alu.list)).upd (by decide : right ∉ alu.list)).upd
      (by decide : left ∉ alu.list)).upd (by decide : right ∉ alu.list)) ht
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).congr ?_ (by unfold dotCost; ring)
  funext k
  cases k <;> first | rfl | exact hl.symm | exact hr.symm | change enc w _ ++ v total = _; rw [hb,List.append_nil]; rfl


/-- The two cells share the same dot product and the same incoming denominator.
Discard the first updated denominator and keep the second. -/
def step : Flow Reg :=
  .seq (dropAll total) <| .seq dotFlow <| .seq (incrFlow alu one level tmp aux) <|
  .seq (copyWord den base tmp aux) <| .seq (copyWord total save tmp aux) <|
  .seq (cell alu x save z level base nextX tmp aux) <|
  .seq (dropAll base) <| .seq (copyWord total save tmp aux) <|
  .seq (cell alu y save q level den nextY tmp aux) <|
  .seq (moveWord nextX x tmp) (moveWord nextY y tmp)

def stepCost (w : ℕ) :=
  2*(w+1) + dotCost w + (9*w+9) + 3*(3*w+3) + 2*cellCost w + 2*(2*w+2)

def live (w n : ℕ) (p r i j l m t : ℤ) (v : Store Reg) : Store Reg
  | .x => enc w i
  | .y => enc w j
  | .z => enc w p
  | .q => enc w r
  | .level => enc w l
  | .den => enc w m
  | .total => enc w t
  | .one => enc w 1
  | .pairWidth => unary w
  | .count => unary n
  | .point => v point
  | .tab => v tab
  | .samples => v samples
  | .size => v size
  | .idx => v idx
  | _ => List.nil

theorem writeCell (X Z C O : Reg) (h : (X :: save :: Z :: level :: C :: O :: tmp :: aux ::
    alu.list).Nodup) (w : ℕ) (i t p l m : ℤ) {v : Store Reg}
    (hx : v X = enc w i) (hb : v save = enc w t) (hz : v Z = enc w p)
    (hl : v level = enc w l) (hc : v C = enc w m) (ho : v O = List.nil)
    (hu : alu.Clear v) (ht : v tmp = List.nil) (ha : v aux = List.nil) :
    Runs (cell alu X save Z level C O tmp aux) v
      (v[C ↦ enc w (m*l)][save ↦ List.nil][X ↦ List.nil][O ↦ enc w (t+i*p*l)]) (cellCost w) :=
  (cell_runs alu X save Z level C O tmp aux h w i t p l m hx hb hz hl hc hu ht ha).congr
    (by rw [ho,List.append_nil]) rfl

theorem transferWord (A B : Reg) (h : [A,B,tmp].Nodup) (w : ℕ) (i : ℤ) {v : Store Reg}
    (ha : v A = enc w i) (hb : v B = List.nil) (ht : v tmp = List.nil) :
    Runs (moveWord A B tmp) v (v[A ↦ List.nil][B ↦ enc w i]) (2*w+2) :=
  (moveWord_runs h _ ha ht).congr (by rw [hb,List.append_nil]) (by rw [enc_length])

local macro "clear_unit" : tactic => `(tactic| (
  intro A hA
  simp [Wiring.list, alu] at hA
  rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl))

theorem step_runs (w n : ℕ) (p r i j l m t : ℤ) (v : Store Reg) :
    let u := i*p+j*r
    Runs step (live w n p r i j l m t v)
      (live w n p r (u+i*p*(l+1)) (u+j*r*(l+1)) (l+1) (m*(l+1)) u v) (stepCost w) := by
  let u := i*p+j*r
  let v0 := live w n p r i j l m t v
  let v1 := v0[total ↦ List.nil]
  let v2 := v1[total ↦ enc w u]
  let v3 := v2[level ↦ enc w (l+1)]
  let v4 := v3[base ↦ enc w m]
  let v5 := v4[save ↦ enc w u]
  let v6 := v5[base ↦ enc w (m*(l+1))][save ↦ List.nil][x ↦ List.nil][nextX ↦ enc w (u+i*p*(l+1))]
  let v7 := v6[base ↦ List.nil]
  let v8 := v7[save ↦ enc w u]
  let v9 := v8[den ↦ enc w (m*(l+1))][save ↦ List.nil][y ↦ List.nil][nextY ↦ enc w (u+j*r*(l+1))]
  let v10 := v9[nextX ↦ List.nil][x ↦ enc w (u+i*p*(l+1))]
  have h1 := eraseWord total w t (v := v0) rfl
  have h2 := dot_runs w i j p r (v := v1) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by clear_unit)
  have h3 := incrFlow_runs alu (One := one) (C := level) (T := tmp) (T' := aux)
    (by decide) w l (s := v2) rfl rfl (by clear_unit) rfl rfl
  have h4 := cloneWord den base (by decide) w m (v := v3) rfl rfl rfl rfl
  have h5 := cloneWord total save (by decide) w u (v := v4) rfl rfl rfl rfl
  have h6 := writeCell x z base nextX (by decide) w i u p (l+1) m (v := v5)
    rfl rfl rfl rfl rfl rfl (by clear_unit) rfl rfl
  have h7 := eraseWord base w (m*(l+1)) (v := v6) rfl
  have h8 := cloneWord total save (by decide) w u (v := v7) rfl rfl rfl rfl
  have h9 := writeCell y q den nextY (by decide) w j u r (l+1) m (v := v8)
    rfl rfl rfl rfl rfl rfl (by clear_unit) rfl rfl
  have h10 := transferWord nextX x (by decide) w (u+i*p*(l+1)) (v := v9) rfl rfl rfl
  have h11 := transferWord nextY y (by decide) w (u+j*r*(l+1)) (v := v10) rfl rfl rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq h11)))))))))).congr ?_ (by unfold stepCost; ring)
  funext k
  cases k <;> rfl

open CoMoMActualStep CoMoMRecursiveEvaluator

def unitMass : Fin 2 → ℕ := fun _ => 1

def numerator (Z : Fin 2 → ℤ) : ℕ → ℤ
  | 0 => 1
  | s+1 => dot unitMass Z (nums unitMass Z s)

theorem numerator_eq (Z : Fin 2 → ℤ) (n : ℕ) (D : Fin 2 → Alphabet 1 → ℚ)
    (hz : ∀ k, D k (active J) = Z k) (P : Alphabet 1 → ℤ) (hp : P (active J) = n) :
    Exec.point 1 D unitMass P = (numerator Z n : ℚ) / n.factorial := by
  cases n with
  | zero =>
    have h : P (active (Alphabet 0)) = 0 := by simpa using hp
    rw [Exec.point]
    simp [h, Exec.point, numerator]
  | succ s =>
    exact point_pair D unitMass Z s (fun _ => by simp [unitMass]) hz P (by simpa using hp)

def atLevel (w n : ℕ) (Z : Fin 2 → ℤ) (s : ℕ) (v : Store Reg) :=
  live w n (Z 0) (Z 1) (nums unitMass Z s 0) (nums unitMass Z s 1)
    s s.factorial (numerator Z s) v

theorem successor (w n : ℕ) (Z : Fin 2 → ℤ) (s : ℕ) (v : Store Reg) :
    Runs step (atLevel w n Z s v) (atLevel w n Z (s+1) v) (stepCost w) := by
  refine (step_runs w n (Z 0) (Z 1) (nums unitMass Z s 0) (nums unitMass Z s 1)
    s s.factorial (numerator Z s) v).congr ?_ rfl
  have hd : dot unitMass Z (nums unitMass Z s) =
      nums unitMass Z s 0 * Z 0 + nums unitMass Z s 1 * Z 1 := by
    simp only [dot, Fin.sum_univ_two, unitMass, Int.natCast_one, one_mul]
    ring
  simp only [atLevel, numerator, nums, nextNum, hd, Nat.factorial_succ,
    Int.natCast_mul, Int.natCast_add, Int.natCast_one, mul_comm ((s : ℤ)+1)]

def tick : Code Reg Bool := .take count fun
  | none => .jump false
  | some _ => .jump true

def levels : Flow Reg := .loop tick step

theorem levels_runs (w n : ℕ) (Z : Fin 2 → ℤ) (v : Store Reg) :
    Runs levels (atLevel w n Z 0 v) (atLevel w 0 Z n v) (n*(stepCost w+1)+1) := by
  let P := fun s => atLevel w (n-s) Z s v
  let Q := fun s => atLevel w (n-s-1) Z s v
  have go : ∀ s < n, execute tick (P s) = (some true,Q s) := by
    intro s hs
    unfold P Q
    generalize he : n-s = r
    cases r with
    | zero => omega
    | succ r =>
      refine Prod.ext rfl ?_
      funext k
      cases k <;> rfl
  have body : ∀ s < n, Runs step (Q s) (P (s+1)) (stepCost w) := by
    intro s _
    unfold Q P
    rw [← Nat.sub_sub]
    exact successor w _ Z s v
  have stop : execute tick (P n) = (some false,atLevel w 0 Z n v) := by
    unfold P
    rw [Nat.sub_self]
    refine Prod.ext rfl ?_
    funext k
    cases k <;> rfl
  exact (Runs.loop_of n P Q (fun _ => stepCost w) go body stop).congr rfl (by simp)

/-- Stored sample t gives the two active entries t and 1+2t. -/
def entries (t : ℕ) : Fin 2 → ℤ := ![(t : ℤ), (t : ℤ)+t+1]

def bank (W n : ℕ) (ts : List ℕ) (out old : List Bool) (k : ℕ) : Store Reg
  | .pairWidth => unary W
  | .size => unary n
  | .samples => ulist ts
  | .tab => out
  | .den => old
  | .idx => unary k
  | _ => List.nil

def prepare : Flow Reg :=
  .seq (moveRun samples point) <| .seq (dropAll den) <|
  .seq (natWordFlow alu pairWidth base point save one z tmp aux) <|
  .seq (dropAll point) <| .seq (copyWord z left tmp aux) <| .seq (copyWord z right tmp aux) <|
  .seq (addInto alu left right q tmp) <| .seq (oneWord pairWidth tmp one) <|
  .seq (incrFlow alu one q tmp aux) <| .seq (oneWord pairWidth tmp x) <|
  .seq (oneWord pairWidth tmp y) <| .seq (oneWord pairWidth tmp total) <|
  .seq (oneWord pairWidth tmp den) <| .seq (zeroWord pairWidth tmp level) (copyWord size count tmp aux)

def prepCost (w n t : ℕ) :=
  2*(t+1) + (w+2) + (t*(9*(w+1)+10)+t+7*w+16) + 2*(3*(w+1)+3) +
    (8*(w+1)+8) + 5*(3*w+7) + (9*(w+1)+9) + (3*(w+1)+2) + (3*n+3)

theorem prepare_runs (w n t k : ℕ) (ts : List ℕ) (out : List Bool) (old : ℤ) :
    Runs prepare (bank (w+1) n (t::ts) out (enc (w+1) old) k)
      (atLevel (w+1) n (entries t) 0 (bank (w+1) n ts out List.nil k)) (prepCost w n t) := by
  let W := w+1
  let v := bank W n (t::ts) out (enc W old) k
  let v1 := v[samples ↦ ulist ts][point ↦ unary t]
  let v2 := v1[den ↦ List.nil]
  let v3 := v2[z ↦ enc W t]
  let v4 := v3[point ↦ List.nil]
  let v5 := v4[left ↦ enc W t]
  let v6 := v5[right ↦ enc W t]
  let v7 := v6[left ↦ List.nil][right ↦ List.nil][q ↦ enc W ((t : ℤ)+t)]
  let v8 := v7[one ↦ enc W 1]
  let v9 := v8[q ↦ enc W ((t : ℤ)+t+1)]
  let v10 := v9[x ↦ enc W 1]
  let v11 := v10[y ↦ enc W 1]
  let v12 := v11[total ↦ enc W 1]
  let v13 := v12[den ↦ enc W 1]
  let v14 := v13[level ↦ enc W 0]
  have h1 : Runs (moveRun samples point) v v1 (t+1) := by
    refine (moveRun_runs (A := samples) (B := point) (by decide) (s := v)
      (a := t) (r := ulist ts) rfl).congr ?_ rfl
    change v[samples ↦ ulist ts][point ↦ unary t ++ List.nil] = _
    rw [List.append_nil]
  have h2 := eraseWord den W old (v := v1) rfl
  have h3 := natWordFlow_runs alu (W := pairWidth) (W' := base) (N := point) (N' := save)
    (One := one) (C := z) (T := tmp) (T' := aux) (by decide) w t (s := v2)
    rfl rfl rfl rfl rfl rfl (by clear_unit) rfl rfl
  have h4 := dropAll_eq (A := point) (unary t) (s := v3) rfl
  have h5 := cloneWord z left (by decide) W t (v := v4) rfl rfl rfl rfl
  have h6 := cloneWord z right (by decide) W t (v := v5) rfl rfl rfl rfl
  have h7 : Runs (addInto alu left right q tmp) v6 v7 (8*W+8) := by
    refine (addInto_runs alu (A := left) (B := right) (C := q) (T := tmp)
      (by decide) W t t (s := v6) rfl rfl (by clear_unit) rfl).congr ?_ rfl
    rw [show v6 q = List.nil from rfl,List.append_nil]
  have h8 := oneWord_runs (W := pairWidth) (W' := tmp) (A := one) (by decide) w (s := v7) rfl rfl rfl
  have h9 := incrFlow_runs alu (One := one) (C := q) (T := tmp) (T' := aux)
    (by decide) W ((t : ℤ)+t) (s := v8) rfl rfl (by clear_unit) rfl rfl
  have h10 := oneWord_runs (W := pairWidth) (W' := tmp) (A := x) (by decide) w (s := v9) rfl rfl rfl
  have h11 := oneWord_runs (W := pairWidth) (W' := tmp) (A := y) (by decide) w (s := v10) rfl rfl rfl
  have h12 := oneWord_runs (W := pairWidth) (W' := tmp) (A := total) (by decide) w (s := v11) rfl rfl rfl
  have h13 := oneWord_runs (W := pairWidth) (W' := tmp) (A := den) (by decide) w (s := v12) rfl rfl rfl
  have h14 : Runs (zeroWord pairWidth tmp level) v13 v14 (3*W+2) := by
    refine (zeroWord_runs (W := pairWidth) (W' := tmp) (A := level) (by decide) W (s := v13)
      rfl rfl).congr ?_ rfl
    rw [show v13 level = List.nil from rfl,List.append_nil,← enc_zero]
  have h15 := copyWord_runs (A := size) (B := count) (T := tmp) (T' := aux)
    (by decide) (s := v14) rfl rfl
  rw [show v14 size = unary n from rfl,show v14 count = List.nil from rfl,List.append_nil,
    length_unary] at h15
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq h15)))))))))))))).congr ?_ ?_
  · funext A
    cases A <;> rfl
  · rw [length_unary]
    unfold prepCost W
    ring

def finish : Flow Reg :=
  .seq (moveWord total tab tmp) <| .seq (moveWord z tab tmp) <|
  .seq (dropAll x) <| .seq (dropAll y) <| .seq (dropAll q) <|
  .seq (dropAll level) (dropAll one)

def record (W n t : ℕ) :=
  enc W t ++ enc W (numerator (entries t) n)

theorem finish_runs (W n t k : ℕ) (ts : List ℕ) (out : List Bool) :
    Runs finish (atLevel W 0 (entries t) n (bank W n ts out List.nil k))
      (bank W n ts (record W n t ++ out) (enc W n.factorial) k) (9*W+9) := by
  let Z := entries t
  let v := atLevel W 0 Z n (bank W n ts out List.nil k)
  let v1 := v[total ↦ List.nil][tab ↦ enc W (numerator Z n) ++ out]
  let v2 := v1[z ↦ List.nil][tab ↦ enc W t ++ (enc W (numerator Z n) ++ out)]
  have h1 := moveWord_runs (A := total) (B := tab) (T := tmp) (by decide)
    (enc W (numerator Z n)) (s := v) rfl rfl
  have h2 := moveWord_runs (A := z) (B := tab) (T := tmp) (by decide)
    (enc W t) (s := v1) rfl rfl
  have h3 := eraseWord x W (nums unitMass Z n 0) (v := v2) rfl
  have h4 := eraseWord y W (nums unitMass Z n 1) (v := v2[x ↦ List.nil]) rfl
  have h5 := eraseWord q W (Z 1) (v := v2[x ↦ List.nil][y ↦ List.nil]) rfl
  have h6 := eraseWord level W n (v := v2[x ↦ List.nil][y ↦ List.nil][q ↦ List.nil]) rfl
  have h7 := eraseWord one W 1 (v := v2[x ↦ List.nil][y ↦ List.nil][q ↦ List.nil][level ↦ List.nil]) rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).congr ?_
    (by simp only [enc_length]; ring)
  unfold record
  rw [List.append_assoc]
  funext A
  cases A <;> rfl

def emit : Flow Reg := .seq prepare (.seq levels finish)

def emitCost (w n t : ℕ) := prepCost w n t + (n*(stepCost (w+1)+1)+1 + (9*(w+1)+9))

theorem emit_runs (w n t k : ℕ) (ts : List ℕ) (out : List Bool) (old : ℤ) :
    Runs emit (bank (w+1) n (t::ts) out (enc (w+1) old) k)
      (bank (w+1) n ts (record (w+1) n t ++ out) (enc (w+1) n.factorial) k)
      (emitCost w n t) :=
  (prepare_runs w n t k ts out old).seq
    ((levels_runs (w+1) n (entries t) (bank (w+1) n ts out List.nil k)).seq
      (finish_runs (w+1) n t k ts out))

def sweep : Flow Reg := .loop (peekCode samples) emit

def records (W n : ℕ) (ts : List ℕ) := (ts.reverse.map (record W n)).flatten

def sweepCost (w n : ℕ) (ts : List ℕ) := (ts.map (fun t => emitCost w n t + 1)).sum + 1

theorem sweep_runs (w n k : ℕ) (ts : List ℕ) (out : List Bool) (old : ℤ) :
    Runs sweep (bank (w+1) n ts out (enc (w+1) old) k)
      (bank (w+1) n List.nil (records (w+1) n ts ++ out)
        (enc (w+1) (if ts = List.nil then old else n.factorial)) k)
      (sweepCost w n ts) := by
  induction ts generalizing old out with
  | nil =>
    apply Runs.exit
    refine Prod.ext rfl ?_
    funext A
    cases A <;> rfl
  | cons t ts ih =>
    let v := bank (w+1) n (t::ts) out (enc (w+1) old) k
    have peek : execute (peekCode samples) v = (some true,v) := by
      have ne : v samples ≠ List.nil := ulist_ne_nil (List.cons_ne_nil _ _)
      cases he : v samples with
      | nil => contradiction
      | cons b bs =>
        simp only [peekCode, execute, he, List.head?_cons, List.tail_cons,
          Function.update_self, Function.update_idem]
        rw [← he, Function.update_eq_self]
    refine (Runs.again peek (emit_runs w n t k ts out old)
      (ih (record (w+1) n t ++ out) n.factorial)).congr ?_ ?_
    · simp [records,List.append_assoc]
    · simp only [sweepCost,List.map_cons,List.sum_cons]
      omega

/-- The sweep pushes records, so index them by the reversed reader list. -/
theorem records_eq (W n : ℕ) (ts : List ℕ) :
    records W n ts = (Lagrange.lagRecords W (fun i => ts.reverse.getD i 0)
      (fun i => numerator (entries (ts.reverse.getD i 0)) n) ts.length).flatten := by
  unfold records Lagrange.lagRecords
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < ts.reverse.length := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,record,List.getD_eq_getElem _ _ h]

def batch : Flow Reg := .seq (oneWord pairWidth tmp den) sweep

theorem batch_runs (w n : ℕ) (ts : List ℕ) :
    Runs batch (bank (w+1) n ts List.nil List.nil ts.length)
      (bank (w+1) n List.nil (Lagrange.lagRecords (w+1) (fun i => ts.reverse.getD i 0)
        (fun i => numerator (entries (ts.reverse.getD i 0)) n) ts.length).flatten
        (enc (w+1) (if ts = List.nil then 1 else n.factorial)) ts.length)
      (3*w+7 + sweepCost w n ts) := by
  have h : Runs (oneWord pairWidth tmp den) (bank (w+1) n ts List.nil List.nil ts.length)
      (bank (w+1) n ts List.nil (enc (w+1) 1) ts.length) (3*w+7) := by
    refine (oneWord_runs (W := pairWidth) (W' := tmp) (A := den) (by decide) w
      (s := bank (w+1) n ts List.nil List.nil ts.length) rfl rfl rfl).congr ?_ rfl
    funext A
    cases A <;> rfl
  exact (h.seq (sweep_runs w n ts.length ts List.nil 1)).congr
    (by rw [List.append_nil,records_eq]) rfl


def evaluate : Flow Reg := .seq (transferAll source samples tmp) batch

def input (W n : ℕ) (ts : List ℕ) :=
  (bank W n List.nil List.nil List.nil ts.length)[source ↦ ulist ts]

def output (W n : ℕ) (ts : List ℕ) :=
  bank W n List.nil (Lagrange.lagRecords W (fun i => ts.getD i 0)
    (fun i => numerator (entries (ts.getD i 0)) n) ts.length).flatten
    (enc W (if ts = List.nil then 1 else n.factorial)) ts.length

def cost (w n : ℕ) (ts : List ℕ) :=
  ((ts.map fun t => 2*t+4).sum + 1) + (3*w+7 + sweepCost w n ts.reverse)

/-- Reverse the unary list once, so pushing records preserves the reader order. -/
theorem evaluate_runs (w n : ℕ) (ts : List ℕ) :
    Runs evaluate (input (w+1) n ts) (output (w+1) n ts) (cost w n ts) := by
  have h := transferAll_runs (A := source) (B := samples) (T := tmp)
    (by decide) (by decide) (by decide) ts (s := input (w+1) n ts) rfl rfl
  have eq : (input (w+1) n ts)[source ↦ List.nil][samples ↦
      ulist ts.reverse ++ input (w+1) n ts samples] =
      bank (w+1) n ts.reverse List.nil List.nil ts.reverse.length := by
    rw [show input (w+1) n ts samples = List.nil from rfl,List.append_nil,List.length_reverse]
    funext A
    cases A <;> rfl
  rw [eq] at h
  exact (h.seq (batch_runs w n ts.reverse)).congr (by simp [output]) rfl

open HasseVertexCoverFPT CoMoMGenericMinors CoMoMCoefficientGrowth

set_option backward.isDefEq.respectTransparency false in
theorem empty_point (I : Input) (t : ℕ) :
    let cs : List (Vertex I) := List.nil
    Exec.point (types cs.length) (perturb (HasseCounting.matrix (Exec.accept cs))
      (integerMatrix (fun i : Slot cs => i.val) (Exec.exponent (types cs.length))) t)
      (fun _ => 1) (fun a => (census (Exec.kind cs) a : ℤ)) =
      (numerator (entries t) I.n : ℚ) / I.n.factorial := by
  let cs : List (Vertex I) := List.nil
  let D := perturb (HasseCounting.matrix (Exec.accept cs))
    (integerMatrix (fun i : Slot cs => i.val) (Exec.exponent (types cs.length))) t
  have hz : ∀ k : Fin 2, D k (active J) = (entries t k : ℚ) := by
    intro k
    unfold D perturb
    rw [Grid.matrix_accept, Grid.integer_power]
    have e : (Exec.number (types cs.length) (active J)).val = 0 := by
      have h := (Exec.number (types cs.length) (active J)).isLt
      change _ < 1 at h
      omega
    rw [e]
    fin_cases k <;> norm_num [Grid.acceptZ, Grid.powerZ, cs, entries]
    ring
  refine numerator_eq (entries t) I.n D hz (fun a => (census (Exec.kind cs) a : ℤ)) ?_
  have hm := census_mass (Exec.kind cs)
  unfold populationDegree at hm
  rw [Finset.sum_eq_single (ι := Alphabet (types cs.length)) (active J)] at hm
  · rw [vertex_card] at hm
    exact congrArg (fun a : ℕ => (a : ℤ)) hm
  · intro a _ h
    exact False.elim (h ((Exec.number _).injective (Subsingleton.elim
      (α := Fin 1) _ _)))
  · simp

theorem round_value (I : Input) (j t : ℕ) (h : Points.order I j = List.nil) :
    Exec.point (types (Points.order I j).length)
      (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1) (Points.roundP I j) =
      (numerator (entries t) I.n : ℚ) / I.n.factorial := by
  unfold Points.roundD Points.roundB Points.roundP
  rw [h]
  exact empty_point I t

/-- The mask and grid size occupy two registers reused by the level loop. -/
def masked (W n G : ℕ) (f : ℕ → Bool) :=
  (bank W n List.nil List.nil List.nil 0)[x ↦ Reader.bits f G][y ↦ unary G]

def fromMask : Flow Reg :=
  .seq (Reader.reader x y left source idx right) evaluate

theorem fromMask_runs (w n G : ℕ) (f : ℕ → Bool) :
    RunsLE fromMask (masked (w+1) n G f) (output (w+1) n (Reader.kept f G))
      (Reader.readerCost G + cost w n (Reader.kept f G)) := by
  let v := masked (w+1) n G f
  have read := Reader.reader_runs (Mask := x) (G := y) (F := left) (P := source)
    (C := idx) (T := right) (by decide) f G v rfl rfl rfl rfl
  rw [show v source = List.nil from rfl,show v idx = List.nil from rfl,
    List.append_nil,List.append_nil] at read
  refine RunsLE.seq (read.congr rfl ?_ le_rfl) ((evaluate_runs w n (Reader.kept f G)).le le_rfl)
  funext A
  cases A <;> rfl

def maskCost (w n G : ℕ) :=
  Reader.readerCost G + (G*(2*G+4)+1 + (3*w+7 + (G*(emitCost w n G+1)+1)))

theorem map_sum_bound (ts : List ℕ) (f : ℕ → ℕ) (b : ℕ) (h : ∀ t ∈ ts, f t ≤ b) :
    (ts.map f).sum ≤ ts.length*b := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
      (h t List.mem_cons_self)

theorem fromMask_bound (w n G : ℕ) (f : ℕ → Bool) :
    RunsLE fromMask (masked (w+1) n G f) (output (w+1) n (Reader.kept f G)) (maskCost w n G) := by
  refine (fromMask_runs w n G f).mono ?_
  have le : ∀ t ∈ Reader.kept f G, t ≤ G := by
    intro t ht
    obtain ⟨j,hj,_,rfl⟩ := Reader.mem_kept.mp ht
    exact hj
  have l := Reader.kept_length_le f G
  have a := map_sum_bound (Reader.kept f G) (fun t => 2*t+4) (2*G+4)
    (fun t ht => by have := le t ht; omega)
  have b := map_sum_bound (Reader.kept f G).reverse (fun t => emitCost w n t+1)
    (emitCost w n G+1) (by
      intro t ht
      have := le t (List.mem_reverse.mp ht)
      unfold emitCost prepCost
      gcongr)
  rw [List.length_reverse] at b
  have ha := a.trans (Nat.mul_le_mul_right _ l)
  have hb := b.trans (Nat.mul_le_mul_right _ l)
  unfold maskCost cost sweepCost
  omega


/-! ### Calling the evaluator from the round controller -/

section Mount
variable {K : Type} [DecidableEq K]

/-- Compile a flow with one return label and rename its stacks. -/
def asRoutine (p : Flow Reg) : Routine Reg p.Lbl Unit := p.code Sum.inl (.inr ())

def invoke (p : Flow Reg) (start : p.Lbl) (σ : Rename Reg K) : Flow K :=
  .call ((asRoutine p).onto σ.map) start (fun _ => .nop)

theorem invoke_exact (p : Flow Reg) (start : p.Lbl)
    (head : p.entry Sum.inl (Sum.inr ()) = Sum.inl start)
    (σ : Rename Reg K) (rest : Store K) {v u : Store Reg} {m : ℕ} (run : Runs p v u m) :
    Runs (invoke p start σ) (σ.embed rest v) (σ.embed rest u) m := by
  have tr := run.trace (P := (asRoutine p).prog) (ι := Sum.inl) (n := .inr ()) (fun _ => rfl)
  rw [head] at tr
  exact Runs.call (k := fun _ : Unit => .nop) (b := 0) (Routine.onto_trace σ (asRoutine p) rest tr) Runs.nop

theorem invoke_runs (p : Flow Reg) (start : p.Lbl)
    (head : p.entry Sum.inl (Sum.inr ()) = Sum.inl start)
    (σ : Rename Reg K) (rest : Store K) {v u : Store Reg} {m : ℕ} (h : RunsLE p v u m) :
    RunsLE (invoke p start σ) (σ.embed rest v) (σ.embed rest u) m := by
  obtain ⟨n,hn,run⟩ := h
  exact ⟨n, hn, invoke_exact p start head σ rest run⟩

/-- The five other grid stacks are discarded before reading the mask.
Their contents are immaterial, but their lengths are charged. -/
def clean : Flow Reg :=
  .seq (dropAll z) <| .seq (dropAll q) <| .seq (dropAll left) <|
  .seq (dropAll right) (dropAll base)

def loaded (W n G : ℕ) (f : ℕ → Bool) (v : Store Reg) :=
  (masked W n G f)[z ↦ v z][q ↦ v q][left ↦ v left][right ↦ v right][base ↦ v base]

def cleanCost (v : Store Reg) :=
  (v z).length + (v q).length + (v left).length + (v right).length + (v base).length + 5

theorem clean_runs (W n G : ℕ) (f : ℕ → Bool) (v : Store Reg) :
    Runs clean (loaded W n G f v) (masked W n G f) (cleanCost v) := by
  let s := loaded W n G f v
  have h1 := dropAll_eq (A := z) (v z) (s := s) rfl
  have h2 := dropAll_eq (A := q) (v q) (s := s[z ↦ List.nil]) rfl
  have h3 := dropAll_eq (A := left) (v left) (s := s[z ↦ List.nil][q ↦ List.nil]) rfl
  let s' := s[z ↦ List.nil][q ↦ List.nil][left ↦ List.nil]
  have h4 := dropAll_eq (A := right) (v right) (s := s') rfl
  have h5 := dropAll_eq (A := base) (v base) (s := s'[right ↦ List.nil]) rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).congr ?_ (by unfold cleanCost; omega)
  funext A
  cases A <;> rfl

def mounted (σ : Rename Reg K) : Flow K :=
  invoke (.seq clean fromMask) (Sum.inl (Sum.inl (Sum.inl ()))) σ

theorem mounted_runs (σ : Rename Reg K) (rest : Store K) (w n G : ℕ) (f : ℕ → Bool)
    (v : Store Reg) :
    RunsLE (mounted σ) (σ.embed rest (loaded (w+1) n G f v))
      (σ.embed rest (output (w+1) n (Reader.kept f G))) (cleanCost v + maskCost w n G) :=
  invoke_runs (.seq clean fromMask) (Sum.inl (Sum.inl (Sum.inl ()))) rfl σ rest
    (((clean_runs (w+1) n G f v).le le_rfl).seq (fromMask_bound w n G f))

/-- A caller supplies a unary pair width and mounts the four Lagrange inputs.
The baseline is the caller's store with private scratch and grid stacks cleared. -/
def baseline (σ : Rename Reg K) (rest : Store K) (n : ℕ) :=
  σ.embed rest (bank 0 n List.nil List.nil List.nil 0)

omit [DecidableEq K] in
theorem unchanged (σ : Rename Reg K) (rest : Store K) (n W : ℕ) (ts : List ℕ)
    (A : K) (h : A ∉ [σ.map idx,σ.map tab,σ.map den,σ.map pairWidth]) :
    σ.embed rest (output W n ts) A = baseline σ rest n A := by
  cases he : σ.inv A with
  | none => exact (σ.embed_out _ _ he).trans (σ.embed_out _ _ he).symm
  | some B =>
    rw [← σ.map_inv he] at h ⊢
    unfold baseline
    rw [Rename.embed_map,Rename.embed_map]
    cases B <;> first | rfl | simp at h

variable (σ : Rename Reg K) (r : Loop.Reg → K) (ρ : Layout.Reg → K) (l : Lagrange.Lag K)
    (I : Input) (j : ℕ) (Wd Out : K) (b rest : Store K)

structure Frame : Prop where
  cnt : l .cnt = σ.map idx
  table : l .tab = σ.map tab
  denominator : l .den = σ.map den
  pw : l .pw = σ.map pairWidth
  inj : Function.Injective l
  disj : ∀ a u, l a ≠ ρ u
  ports : ∀ a, l a ≠ Wd ∧ l a ≠ Out
  lag : ∀ a, a ∉ Lagrange.Reg.input → baseline σ rest I.n (l a) = List.nil
  grid : ∀ a, a ∉ [Layout.Reg.H, .Nv] → baseline σ rest I.n (ρ a) = List.nil
  wd : baseline σ rest I.n Wd = unary (Points.interpWidth I.n)
  out : baseline σ rest I.n Out = List.nil
  other : ∀ A, (∀ a, l a ≠ A) → (∀ u, u ∉ [Layout.Reg.H, .Nv] → ρ u ≠ A) →
    A ≠ Wd → A ≠ Out →
    baseline σ rest I.n A = Points.gridded r ρ I j Wd (Points.interpWidth I.n) b A

theorem evaluated (H : Frame σ r ρ l I j Wd Out b rest) (W : ℕ) (ts : List ℕ) :
    Points.Evaluated r ρ l I j Wd Out (Points.interpWidth I.n) b (fun i => ts.getD i 0)
      (fun i => numerator (entries (ts.getD i 0)) I.n)
      (if ts = List.nil then 1 else I.n.factorial) ts.length W
      (σ.embed rest (output W I.n ts)) := by
  have keep (A : K) (h : ∀ a ∈ Lagrange.Reg.input, l a ≠ A) :
      σ.embed rest (output W I.n ts) A = baseline σ rest I.n A := by
    apply unchanged
    rw [← H.cnt,← H.table,← H.denominator,← H.pw]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨(h .cnt (by decide)).symm,(h .tab (by decide)).symm,
      (h .den (by decide)).symm,(h .pw (by decide)).symm⟩
  constructor
  · rw [H.cnt,Rename.embed_map]; rfl
  · rw [H.table,Rename.embed_map]; rfl
  · rw [H.denominator,Rename.embed_map]; rfl
  · rw [H.pw,Rename.embed_map]; rfl
  · intro a ha
    exact (keep (l a) fun u hu e => ha (H.inj e ▸ hu)).trans (H.lag a ha)
  · intro a ha
    exact (keep _ fun u _ => H.disj u a).trans (H.grid a ha)
  · exact (keep _ fun u _ => (H.ports u).1).trans H.wd
  · exact (keep _ fun u _ => (H.ports u).2).trans H.out
  · intro A h h' h1 h2
    exact (keep A fun u _ => h u).trans (H.other A h h' h1 h2)

/-- This is the run field of the restricted stage, conditional on preparation
of the width and wiring. The samples and their values use the round's own order. -/
theorem prepared_round (H : Frame σ r ρ l I j Wd Out b rest)
    (w m : ℕ) (v : Store Reg) (prep : Flow K)
    (hp : RunsLE prep (Points.gridded r ρ I j Wd (Points.interpWidth I.n) b)
      (σ.embed rest (loaded (w+1) I.n
        (Layout.points (Points.order I j).length (Fintype.card (Vertex I)))
        (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))) v)) m) :
    ∃ s, Points.Evaluated r ρ l I j Wd Out (Points.interpWidth I.n) b
      (fun i => (Reader.retained I).getD i 0)
      (fun i => numerator (entries ((Reader.retained I).getD i 0)) I.n)
      (if Reader.retained I = List.nil then 1 else I.n.factorial)
      (Reader.retained I).length (w+1) s ∧
      RunsLE (.seq prep (mounted σ)) (Points.gridded r ρ I j Wd (Points.interpWidth I.n) b)
        s (m + (cleanCost v + maskCost w I.n
          (Layout.points (Points.order I j).length (Fintype.card (Vertex I))))) := by
  have run := hp.seq (mounted_runs σ rest w I.n _ _ v)
  rw [Reader.retained_round] at run
  exact ⟨_,evaluated σ r ρ l I j Wd Out b rest H (w+1) (Reader.retained I),run⟩

end Mount
end HasseCounting.Stack.PointEval.Two
