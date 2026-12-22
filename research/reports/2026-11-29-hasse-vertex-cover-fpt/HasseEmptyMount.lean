import HasseEmptyWidth

/-! Wiring for the empty-core branch. The grid counter is preserved while
two unary squarings produce the pair width. -/
namespace HasseCounting.Stack.PointEval.Two
open HasseVertexCoverFPT Arith Routines Reg
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def expand : Flow Reg :=
  .seq (copyAll y a tmp) <| .seq (Layout.mulU y b a c tmp) <|
  .seq (copyAll c d tmp) <| .seq (Layout.mulU c b d pairWidth tmp) <|
  .seq (dropAll a) <| .seq (dropAll c) (dropAll d)

def expandCost (G : ℕ) :=
  2*G+2 + (Layout.mulUCost G G + (2*G^2+2 + (Layout.mulUCost (G^2) (G^2) +
    (G+1 + (G^2+1 + (G^2+1))))))

theorem expand_runs (G n : ℕ) (F : ℕ → Bool) (v : Store Reg) :
    RunsLE expand (loaded 0 n G F v) (loaded (G^4) n G F v) (expandCost G) := by
  let s := loaded 0 n G F v
  have h1 := Layout.copyU_runs (X := y) (Y := a) (T := tmp) (x := G) (y := 0)
    (s := s) (by decide) rfl rfl rfl rfl
  let s1 := s[a ↦ unary G]
  have h2 := Layout.mulU_runs' (X := y) (X' := b) (Y := a) (Z := c) (T := tmp)
    (x := G) (y := G) (z := 0) (v := G^2) (s := s1) (by decide) rfl rfl rfl rfl rfl (by ring)
  let s2 := s1[c ↦ unary (G^2)]
  have h3 := Layout.copyU_runs (X := c) (Y := d) (T := tmp) (x := G^2) (y := 0)
    (s := s2) (by decide) rfl rfl rfl rfl
  let s3 := s2[d ↦ unary (G^2)]
  have h4 := Layout.mulU_runs' (X := c) (X' := b) (Y := d) (Z := pairWidth) (T := tmp)
    (x := G^2) (y := G^2) (z := 0) (v := G^4) (s := s3) (by decide) rfl rfl rfl rfl rfl (by ring)
  let s4 := s3[pairWidth ↦ unary (G^4)]
  have h5 := Layout.dropU_runs (A := a) (a := G) (s := s4) rfl
  have h6 := Layout.dropU_runs (A := c) (a := G^2) (s := s4[a ↦ List.nil]) rfl
  have h7 := Layout.dropU_runs (A := d) (a := G^2) (s := s4[a ↦ List.nil][c ↦ List.nil]) rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).congr rfl ?_ le_rfl
  funext u
  cases u <;> rfl

namespace Empty

inductive Port
  | work (u : Reg)
  | loop (u : Loop.Reg)
  | grid (u : Layout.Reg)
  | lag (u : Lagrange.Reg)
  | wd | out
  deriving DecidableEq

def wire : Rename Reg Port where
  map := Port.work
  inv
    | .work u => some u
    | _ => none
  inv_map _ := rfl
  map_inv := by intro u v h; cases u <;> simp_all

def loop : Loop.Reg → Port
  | .width => .work size
  | u => .loop u

def layout (u : Layout.Reg) : Port :=
  if u = .H then loop .size else if u = .Nv then loop .width else
  if u = .grid .G then .work y else if u = .grid .Mask then .work x else
  if u = .Wd then .work z else if u = .Qc then .work q else
  if u = .Pc then .work left else if u = .Dt then .work right else
  if u = .Bt then .work base else .grid u

def lag : Lagrange.Lag Port
  | .cnt => .work idx
  | .tab => .work tab
  | .den => .work den
  | .pw => .work pairWidth
  | u => .lag u

def residual (n : ℕ) : Store Reg
  | .z => unary (Layout.width 0 n + 1)
  | .q => unary 2
  | _ => []

variable (I : Input) (j : ℕ) (B : Store Port)
def rest := Cons.staged loop I j .wd (Points.interpWidth I.n) B

structure Clear : Prop where
  work : ∀ u, u ≠ size → B (.work u) = []
  grid : ∀ u, B (.grid u) = []
  lag : ∀ u, B (.lag u) = []
  out : B .out = []

noncomputable def bit := Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))

theorem initial (h : Points.order I j = []) (hc : Clear B) :
    Points.gridded loop layout I j .wd (Points.interpWidth I.n) B =
      wire.embed (rest I j B) (loaded 0 I.n (span I.n) (bit I j) (residual I.n)) := by
  have hl : (Points.order I j).length = 0 := by rw [h]; rfl
  unfold Points.gridded Points.gridOn
  unfold Points.order at hl
  rw [hl, vertex_card, grid_span]
  unfold bit
  rw [vertex_card]
  funext u
  cases u with
  | work v => cases v <;> first | rfl | exact hc.work _ (by decide)
  | _ => rfl

theorem frame (h : Points.order I j = []) (hc : Clear B) :
    Frame wire loop layout lag I j .wd .out B (rest I j B) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · let back : Port → Lagrange.Reg
      | .work .idx => .cnt
      | .work .tab => .tab
      | .work .den => .den
      | .work .pairWidth => .pw
      | .lag u => u
      | _ => .cnt
    exact Function.LeftInverse.injective (g := back) (by intro u; cases u <;> rfl)
  · intro u v
    have aux : ∀ p : Port, p ∈ [loop .size, loop .width, .work y, .work x,
        .work z, .work q, .work left, .work right, .work base, .grid v] → lag u ≠ p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> intro e <;> cases e
    apply aux
    unfold layout
    split_ifs <;> simp
  · intro u; cases u <;> exact ⟨by intro h; cases h,by intro h; cases h⟩
  · intro u hu
    cases u <;> first | exact hc.lag _ | exact False.elim (hu (by decide))
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hu
    unfold layout
    rw [if_neg hu.1,if_neg hu.2]
    split_ifs <;> first | rfl | exact hc.grid _
  · rfl
  · exact hc.out
  · intro A _ hg _ _
    have hx := hg (.grid .Mask) (by decide)
    have hy := hg (.grid .G) (by decide)
    have hz := hg .Wd (by decide)
    have hq := hg .Qc (by decide)
    rw [initial I j B h hc]
    cases A with
    | work u => cases u <;> first | rfl | exact False.elim (hx rfl) | exact False.elim (hy rfl) | exact False.elim (hz rfl) | exact False.elim (hq rfl)
    | _ => rfl

def prep := invoke expand (Sum.inl (Sum.inl (Sum.inl ()))) wire

def roundCost (n : ℕ) := expandCost (span n) +
  (cleanCost (residual n) + maskCost (pairBits n - 1) n (span n))

theorem run (h : Points.order I j = []) (hc : Clear B) :
    ∃ s, Points.Evaluated loop layout lag I j .wd .out (Points.interpWidth I.n) B
      (fun i => (Reader.retained I).getD i 0)
      (fun i => numerator (entries ((Reader.retained I).getD i 0)) I.n)
      (if Reader.retained I = [] then 1 else I.n.factorial)
      (Reader.retained I).length (pairBits I.n) s ∧
      RunsLE (.seq prep (mounted wire))
        (Points.gridded loop layout I j .wd (Points.interpWidth I.n) B) s (roundCost I.n) := by
  have hp := invoke_runs expand (Sum.inl (Sum.inl (Sum.inl ()))) rfl wire (rest I j B)
    (expand_runs (span I.n) I.n (bit I j) (residual I.n))
  rw [← initial I j B h hc] at hp
  have hg : Layout.points (Points.order I j).length (Fintype.card (Vertex I)) = span I.n := by
    rw [h,vertex_card]; exact grid_span _
  have hw : pairBits I.n - 1 + 1 = pairBits I.n :=
    Nat.sub_add_cancel ((Points.interpWidth_pos _).trans (width_le _))
  have hr := prepared_round wire loop layout lag I j .wd .out B (rest I j B)
    (frame I j B h hc) (pairBits I.n - 1) (expandCost (span I.n)) (residual I.n) prep
  rw [hg,hw] at hr
  exact hr hp

theorem round_bound (n : ℕ) :
    span n + pairBits n + roundCost n ≤ 2^80 * (n+1)^10 := by
  have he : cleanCost (residual n) = (Layout.width 0 n + 1) + 2 + 5 := by
    simp [cleanCost,residual]
  unfold roundCost
  rw [he]
  have hw : Layout.width 0 n = 1 * (2*1+(span n+1)) := by
    unfold Layout.width
    rw [grid_span]
    rfl
  rw [hw]
  have hm : maskCost (pairBits n - 1) n (span n) ≤ maskCost (pairBits n) n (span n) := by
    unfold maskCost emitCost prepCost stepCost dotCost cellCost mulCost Mul.ticks
    gcongr <;> omega
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hm _) _) _).trans ?_
  unfold maskCost Reader.readerCost emitCost prepCost stepCost dotCost cellCost mulCost Mul.ticks
    expandCost Layout.mulUCost pairBits span
  poly_le

end Empty
end HasseCounting.Stack.PointEval.Two
