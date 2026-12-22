import HassePointEvaluation

/-! Two slots and unit multiplicities, as in the empty-core round. -/
namespace HasseCounting.Stack.PointEval.Two
open Arith Routines

inductive Reg
  | a | b | c | d | e | f | g
  | x | y | z | q | level | den | one | total | tmp | aux
  | left | right | save | base | nextX | nextY
  | count | width | point | tab | samples | size
  deriving DecidableEq, Fintype

open Reg

def alu : Wiring Reg := ⟨a,b,c,d,e,f,g⟩

local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem cloneWord (A B : Reg) (h : [A,B,tmp,aux].Nodup)
    (w : ℕ) (i : ℤ) {v : Store Reg} (ha : v A = enc w i) (hb : v B = [])
    (ht : v tmp = []) (hu : v aux = []) :
    Runs (copyWord A B tmp aux) v (v[B ↦ enc w i]) (3*w+3) := by
  exact (copyWord_runs h ht hu).congr (by rw [ha,hb,List.append_nil]) (by rw [ha,enc_length])

theorem eraseWord (A : Reg) (w : ℕ) (i : ℤ) {v : Store Reg} (ha : v A = enc w i) :
    Runs (dropAll A) v (v[A ↦ []]) (w+1) :=
  (dropAll_eq _ ha).congr rfl (by rw [enc_length])

def dotFlow : Flow Reg :=
  .seq (copyWord x left tmp aux) <| .seq (copyWord y right tmp aux) <|
  .seq (mulByFlow alu z left tmp aux) <| .seq (mulByFlow alu q right tmp aux) <|
  addInto alu left right total tmp

def dotCost (w : ℕ) := 2*(3*w+3) + 2*(7*w+7+mulCost w) + (8*w+8)

set_option maxHeartbeats 2000000

theorem dot_runs (w : ℕ) (i j p r : ℤ) {v : Store Reg}
    (hx : v x = enc w i) (hy : v y = enc w j) (hz : v z = enc w p) (hq : v q = enc w r)
    (hl : v left = []) (hr : v right = []) (ht : v tmp = []) (hu : v aux = [])
    (hb : v total = []) (hc : alu.Clear v) :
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
  | .width => unary w
  | .count => unary n
  | .point => v point
  | .tab => v tab
  | .samples => v samples
  | .size => v size
  | _ => []

theorem writeCell (X Z C O : Reg) (h : (X :: save :: Z :: level :: C :: O :: tmp :: aux ::
    alu.list).Nodup) (w : ℕ) (i t p l m : ℤ) {v : Store Reg}
    (hx : v X = enc w i) (hb : v save = enc w t) (hz : v Z = enc w p)
    (hl : v level = enc w l) (hc : v C = enc w m) (ho : v O = [])
    (hu : alu.Clear v) (ht : v tmp = []) (ha : v aux = []) :
    Runs (cell alu X save Z level C O tmp aux) v
      (v[C ↦ enc w (m*l)][save ↦ []][X ↦ []][O ↦ enc w (t+i*p*l)]) (cellCost w) :=
  (cell_runs alu X save Z level C O tmp aux h w i t p l m hx hb hz hl hc hu ht ha).congr
    (by rw [ho,List.append_nil]) rfl

theorem transferWord (A B : Reg) (h : [A,B,tmp].Nodup) (w : ℕ) (i : ℤ) {v : Store Reg}
    (ha : v A = enc w i) (hb : v B = []) (ht : v tmp = []) :
    Runs (moveWord A B tmp) v (v[A ↦ []][B ↦ enc w i]) (2*w+2) :=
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
  let v1 := v0[total ↦ []]
  let v2 := v1[total ↦ enc w u]
  let v3 := v2[level ↦ enc w (l+1)]
  let v4 := v3[base ↦ enc w m]
  let v5 := v4[save ↦ enc w u]
  let v6 := v5[base ↦ enc w (m*(l+1))][save ↦ []][x ↦ []][nextX ↦ enc w (u+i*p*(l+1))]
  let v7 := v6[base ↦ []]
  let v8 := v7[save ↦ enc w u]
  let v9 := v8[den ↦ enc w (m*(l+1))][save ↦ []][y ↦ []][nextY ↦ enc w (u+j*r*(l+1))]
  let v10 := v9[nextX ↦ []][x ↦ enc w (u+i*p*(l+1))]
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
end HasseCounting.Stack.PointEval.Two
