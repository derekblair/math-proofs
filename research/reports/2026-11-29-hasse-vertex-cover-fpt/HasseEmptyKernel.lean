import HasseEmptyOperands

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Arith Routines Reg PointEval
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The caller's sample word is outside this image. The two outputs
land directly on the divider's operand stacks. -/
def twoWire : Rename Two.Reg Reg where
  map
    | .a => .work 0
    | .b => .work 1
    | .c => .work 2
    | .d => .work 3
    | .e => .work 4
    | .f => .work 5
    | .g => .work 6
    | .x => .work 7
    | .y => .work 8
    | .z => .work 9
    | .q => .work 10
    | .level => .work 11
    | .den => .b
    | .one => .work 12
    | .total => .a
    | .tmp => .work 13
    | .aux => .work 14
    | .left => .work 15
    | .right => .work 16
    | .save => .work 17
    | .base => .work 18
    | .nextX => .work 19
    | .nextY => .work 20
    | .source => .work 21
    | .idx => .work 22
    | .count => .work 23
    | .pairWidth => .pw
    | .point => .point
    | .tab => .work 24
    | .samples => .work 25
    | .size => .size
  inv
    | .pw => some .pairWidth
    | .size => some .size
    | .point => some .point
    | .a => some .total
    | .b => some .den
    | .work i => match i.val with
      | 0 => some .a
      | 1 => some .b
      | 2 => some .c
      | 3 => some .d
      | 4 => some .e
      | 5 => some .f
      | 6 => some .g
      | 7 => some .x
      | 8 => some .y
      | 9 => some .z
      | 10 => some .q
      | 11 => some .level
      | 12 => some .one
      | 13 => some .tmp
      | 14 => some .aux
      | 15 => some .left
      | 16 => some .right
      | 17 => some .save
      | 18 => some .base
      | 19 => some .nextX
      | 20 => some .nextY
      | 21 => some .source
      | 22 => some .idx
      | 23 => some .count
      | 24 => some .tab
      | 25 => some .samples
      | _ => none
    | _ => none
  inv_map := by intro reg; cases reg <;> rfl
  map_inv := by
    intro x reg h
    cases x with
    | work i =>
      dsimp only at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      all_goals subst reg; dsimp only; apply congrArg work; apply Fin.ext; symm; assumption
    | _ => first | contradiction | simp at h; subst reg; rfl

def buildTwo : Flow Reg :=
  Two.invoke Two.assemble (Sum.inl (Sum.inl ())) twoWire

theorem buildTwo_runs (w n t : ℕ) (v : Store Reg)
    (hp : v pw = unary (w+1)) (hn : v size = unary n) (ha : v a = List.nil) (hb : v b = List.nil)
    (hs : ∀ i, v (work i) = List.nil) :
    RunsLE buildTwo (v[point ↦ unary t])
      (v[point ↦ List.nil][a ↦ enc (w+1) (Two.numerator (Two.entries t) n)]
        [b ↦ enc (w+1) n.factorial]) (Two.assembleCost w n t) := by
  have r := Two.invoke_runs Two.assemble (Sum.inl (Sum.inl ())) rfl twoWire v
    ((Two.assemble_runs w n t).le le_rfl)
  refine r.congr ?_ ?_ le_rfl
  all_goals
    funext x
    cases hx : twoWire.inv x with
    | some reg =>
      rw [← twoWire.map_inv hx, Rename.embed_map]
      cases reg <;> first | rfl | exact hp.symm | exact hn.symm | exact ha.symm | exact hb.symm | exact (hs _).symm
    | none =>
      rw [twoWire.embed_out _ _ hx]
      cases x <;> first | rfl | contradiction

def emptySolve : Flow Reg :=
  .seq buildTwo <| .seq (divFlow alu) (moveWord c total tmp)

def emptyCost (w n t : ℕ) :=
  Two.assembleCost w n t + (15*(w+2) + Div.ticks (w+1) (w+1) + (2*(w+1)+2))

theorem emptySolve_runs (I : Input) (j t : ℕ) (h : Points.order I j = List.nil)
    (ht : t ∈ Reader.retained I) (w : ℕ) (hw : width I = w+1)
    (k : ℕ) (rest : List ℕ) (out : List Bool) :
    let v := bank (context I j) (w+1) k rest out
    RunsLE emptySolve (v[point ↦ unary t][z ↦ enc (w+1) t])
      (v[z ↦ enc (w+1) t][total ↦ enc (w+1) (numerator I j t)]) (emptyCost w I.n t) := by
  let v := (bank (context I j) (w+1) k rest out)[z ↦ enc (w+1) t]
  let u := v[point ↦ List.nil][a ↦ enc (w+1) (Two.numerator (Two.entries t) I.n)]
    [b ↦ enc (w+1) I.n.factorial]
  have r := buildTwo_runs w I.n t v rfl rfl rfl rfl (fun _ => rfl)
  have s := empty_divide I j t h ht w hw u rfl rfl rfl rfl rfl rfl rfl
  have m := moveWord_runs (A := c) (B := total) (T := tmp) (by decide)
    (enc (w+1) (numerator I j t))
    (s := u[a ↦ List.nil][b ↦ List.nil][c ↦ enc (w+1) (numerator I j t)]) rfl rfl
  refine (r.seq (s.seq (m.le le_rfl))).congr ?_ ?_ (by rw [enc_length]; exact le_rfl)
  · funext x; cases x <;> rfl
  · rw [show (u[a ↦ List.nil][b ↦ List.nil][c ↦ enc (w+1) (numerator I j t)]) total = List.nil from rfl,
      List.append_nil]
    funext x; cases x <;> rfl

end HasseCounting.Stack.SampleSweep
