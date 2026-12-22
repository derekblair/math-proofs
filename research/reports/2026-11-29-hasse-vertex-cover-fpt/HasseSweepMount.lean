import HasseSweepBound
import HasseEmptyBounds

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Arith Routines Reg
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def loaded (u : Context) (G : ℕ) (test : ℕ → Bool) :=
  let h := u.h
  let W := Layout.width h u.n
  let M := 2*h+2
  let c := h*(h+3)
  (masked u 0 G test)[z ↦ unary (W+1)][a ↦ unary M][b ↦ unary c]
    [d ↦ (Minor.pTable M c W (Grid.acceptZ h)).flatten]
    [e ↦ (Minor.pTable M c W Grid.powerZ).flatten]

def clean : Flow Reg :=
  .seq (dropAll z) <| .seq (dropAll a) <| .seq (dropAll b) <|
  .seq (dropAll d) (dropAll e)

def cleanCost (h n : ℕ) :=
  let W := Layout.width h n + 1
  let M := 2*h+2
  let c := h*(h+3)
  W + M + c + 2*(c*M*W) + 5

theorem clean_runs (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs clean (loaded u G test) (masked u 0 G test) (cleanCost u.h u.n) := by
  let s := loaded u G test
  have h1 := dropAll_eq (A := z) (s z) (s := s) rfl
  have h2 := dropAll_eq (A := a) (s a) (s := s[z ↦ []]) rfl
  have h3 := dropAll_eq (A := b) (s b) (s := s[z ↦ []][a ↦ []]) rfl
  let s' := s[z ↦ []][a ↦ []][b ↦ []]
  have h4 := dropAll_eq (A := d) (s d) (s := s') rfl
  have h5 := dropAll_eq (A := e) (s e) (s := s'[d ↦ []]) rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).congr ?_ ?_
  · funext x
    cases x <;> rfl
  · simp [s,loaded,cleanCost,Grid.length_flatten_pTable]
    <;> ring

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
  | .size => .work core
  | .census => .work counts
  | u => .loop u

def layout (u : Layout.Reg) : Port :=
  if u = .H then loop .size else if u = .Nv then loop .width else
  if u = .grid .G then .work grid else if u = .grid .Mask then .work mask else
  if u = .Wd then .work z else if u = .Qc then .work a else
  if u = .Pc then .work b else if u = .Dt then .work d else
  if u = .Bt then .work e else .grid u

def lag : Lagrange.Lag Port
  | .cnt => .work idx
  | .tab => .work tab
  | .den => .work den
  | .pw => .work pw
  | u => .lag u

noncomputable def scratch : List Port :=
  (((Finset.univ.filter fun v : Reg => v ≠ size ∧ v ≠ core ∧ v ≠ counts).image Port.work ∪ Finset.univ.image Port.grid) ∪
    Finset.univ.image Port.lag).toList

theorem scratch_mem (p : Port) : p ∈ scratch ↔
    (∃ u, (u ≠ size ∧ u ≠ core ∧ u ≠ counts) ∧ Port.work u = p) ∨ (∃ u, Port.grid u = p) ∨ (∃ u, Port.lag u = p) := by
  simp [scratch]

theorem mount : Points.Mount loop layout .wd .out scratch := by
  constructor
  · let back : Port → Layout.Reg
      | .work .core => .H
      | .work .size => .Nv
      | .work .grid => .grid .G
      | .work .mask => .grid .Mask
      | .work .z => .Wd
      | .work .a => .Qc
      | .work .b => .Pc
      | .work .d => .Dt
      | .work .e => .Bt
      | .grid u => u
      | _ => .H
    apply Function.LeftInverse.injective (g := back)
    intro u
    unfold layout
    split_ifs <;> subst_vars <;> rfl
  · rfl
  · rfl
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hu
    unfold layout
    rw [ite_eq_right hu.1, ite_eq_right hu.2]
    split_ifs <;> simp [scratch_mem]
  · have hn : scratch.Nodup := Finset.nodup_toList _
    simp [hn,scratch_mem]
  · intro p hp u e
    subst p
    cases u <;> simp [loop,scratch_mem] at hp

theorem lag_mem (u : Lagrange.Reg) : lag u ∈ scratch := by
  cases u <;> simp [lag,scratch_mem]

/-- Compile a flow with one return label and rename its stacks. -/
def asRoutine (p : Flow Reg) : Routine Reg p.Lbl Unit := p.code Sum.inl (.inr ())

def invoke {K : Type} [DecidableEq K] (p : Flow Reg) (start : p.Lbl) (σ : Rename Reg K) : Flow K :=
  .call ((asRoutine p).onto σ.map) start (fun _ => .nop)

theorem invoke_runs {K : Type} [DecidableEq K] (p : Flow Reg) (start : p.Lbl)
    (head : p.entry Sum.inl (Sum.inr ()) = Sum.inl start)
    (σ : Rename Reg K) (rest : Store K) {v u : Store Reg} {m : ℕ} (h : RunsLE p v u m) :
    RunsLE (invoke p start σ) (σ.embed rest v) (σ.embed rest u) m := by
  obtain ⟨n,hn,run⟩ := h
  have tr := run.trace (P := (asRoutine p).prog) (ι := Sum.inl) (n := .inr ()) (fun _ => rfl)
  rw [head] at tr
  exact ⟨n,hn,Runs.call (k := fun _ : Unit => .nop) (b := 0) (Routine.onto_trace σ (asRoutine p) rest tr) Runs.nop⟩

def mounted (q p : Flow Reg) : Flow Port :=
  invoke (.seq clean (.seq q (fromMask p))) (Sum.inl (Sum.inl (Sum.inl ()))) wire

variable (I : Input) (j : ℕ) (B : Store Port)

def rest := Cons.staged loop I j .wd (Points.interpWidth I.n) B
noncomputable def bit := Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))

theorem initial (hb : ∀ x ∈ scratch, B x = []) :
    Points.gridded loop layout I j .wd (Points.interpWidth I.n) B =
      wire.embed (rest I j B) (loaded (context I j) (limit I) (bit I j)) := by
  unfold Points.gridded bit Points.gridOn
  rw [Points.pick_length,vertex_card]
  funext x
  cases x with
  | work v => cases v <;> first | rfl | exact hb _ (by simp [scratch_mem])
  | _ => rfl

theorem evaluated (hb : ∀ x ∈ scratch, B x = []) (ho : B .out = []) :
    Points.Evaluated loop layout lag I j .wd .out (Points.interpWidth I.n) B
      (Reader.sample I) (fun i => (Reader.value I j i).num) 1 (Reader.retained I).length
      (width I) (wire.embed (rest I j B)
        (output (context I j) (width I) (Reader.retained I) (numerator I j))) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro x hx
    cases x <;> first | exact False.elim (hx (by decide)) | exact hb _ (by simp [scratch_mem])
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    unfold layout
    rw [ite_eq_right hx.1,ite_eq_right hx.2]
    split_ifs <;> first | rfl | exact hb _ (by simp [scratch_mem])
  · rfl
  · exact ho
  · intro x hl hg _ _
    have hm := hg (.grid .Mask) (by decide)
    have hy := hg (.grid .G) (by decide)
    have hz := hg .Wd (by decide)
    have ha := hg .Qc (by decide)
    have hc := hg .Pc (by decide)
    have hd := hg .Dt (by decide)
    have he := hg .Bt (by decide)
    rw [initial I j B hb]
    cases x with
    | work v =>
      cases v <;> first | rfl | exact False.elim (hm rfl) | exact False.elim (hy rfl)
        | exact False.elim (hz rfl) | exact False.elim (ha rfl) | exact False.elim (hc rfl)
        | exact False.elim (hd rfl) | exact False.elim (he rfl) | exact False.elim (hl .cnt rfl)
        | exact False.elim (hl .tab rfl) | exact False.elim (hl .den rfl) | exact False.elim (hl .pw rfl)
    | _ => rfl

end HasseCounting.Stack.SampleSweep
