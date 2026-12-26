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
  have h2 := dropAll_eq (A := a) (s a) (s := s[z ↦ List.nil]) rfl
  have h3 := dropAll_eq (A := b) (s b) (s := s[z ↦ List.nil][a ↦ List.nil]) rfl
  let s' := s[z ↦ List.nil][a ↦ List.nil][b ↦ List.nil]
  have h4 := dropAll_eq (A := d) (s d) (s := s') rfl
  have h5 := dropAll_eq (A := e) (s e) (s := s'[d ↦ List.nil]) rfl
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).congr ?_ ?_
  · funext x
    cases x <;> rfl
  · simp [s,loaded,cleanCost,-List.length_flatten,Grid.length_flatten_pTable]
    ring

set_option backward.isDefEq.respectTransparency false
deriving instance Fintype for Cover.Reg
deriving instance Fintype for Census.Reg
deriving instance Fintype for Loop.Reg

inductive Private
  | reg (u : Reg)
  | loop (u : Loop.Reg)
  | grid (u : Layout.Reg)
  | lag (u : Lagrange.Reg)
  | wd | out | acc | spare
  deriving DecidableEq, Fintype

abbrev Bus := Port Private
def slot (u : Reg) : Bus := .work (.reg u)
def wire : Rename Reg Bus where
  map
    | .size => .size
    | u => slot u
  inv
    | .size => some .size
    | .work (.reg .size) => none
    | .work (.reg u) => some u
    | _ => none
  inv_map := by intro u; cases u <;> rfl
  map_inv := by
    intro u v h
    cases u with
    | work x =>
      cases x with
      | reg y => cases y <;> simp_all [slot] <;> subst v <;> rfl
      | _ => contradiction
    | size => simp at h; subst v; rfl
    | _ => contradiction

def loop : Loop.Reg → Bus
  | .width => .size
  | .table => .source
  | .size => slot core
  | .census => slot counts
  | u => .work (.loop u)

def layout (u : Layout.Reg) : Bus :=
  if u = .H then loop .size else if u = .Nv then loop .width else
  if u = .grid .G then slot grid else if u = .grid .Mask then slot mask else
  if u = .Wd then slot z else if u = .Qc then slot a else
  if u = .Pc then slot b else if u = .Dt then slot d else
  if u = .Bt then slot e else .work (.grid u)

def lag : Lagrange.Lag Bus
  | .cnt => slot idx
  | .tab => slot tab
  | .den => slot den
  | .pw => slot pw
  | u => .work (.lag u)

noncomputable def scratch : List Bus :=
  (((Finset.univ.filter fun v : Reg => v ≠ size ∧ v ≠ core ∧ v ≠ counts).image slot ∪ Finset.univ.image (fun x => Port.work (Private.grid x))) ∪
    Finset.univ.image (fun x => Port.work (Private.lag x))).toList

theorem scratch_mem (p : Bus) : p ∈ scratch ↔
    (∃ u, (u ≠ size ∧ u ≠ core ∧ u ≠ counts) ∧ slot u = p) ∨ (∃ u, (fun x => Port.work (Private.grid x)) u = p) ∨ (∃ u, (fun x => Port.work (Private.lag x)) u = p) := by
  simp [scratch,slot]

theorem mount : Points.Mount loop layout (.work .wd) (.work .out) scratch := by
  constructor
  · let back : Bus → Layout.Reg
      | .work (.reg .core) => .H
      | .size => .Nv
      | .work (.reg .grid) => .grid .G
      | .work (.reg .mask) => .grid .Mask
      | .work (.reg .z) => .Wd
      | .work (.reg .a) => .Qc
      | .work (.reg .b) => .Pc
      | .work (.reg .d) => .Dt
      | .work (.reg .e) => .Bt
      | .work (.grid u) => u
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
    split_ifs <;> simp [slot,scratch_mem]
  · have hn : scratch.Nodup := Finset.nodup_toList _
    simp [hn,slot,scratch_mem]
  · intro p hp u e
    subst p
    cases u <;> simp [loop,slot,scratch_mem] at hp

theorem lag_mem (u : Lagrange.Reg) : lag u ∈ scratch := by
  cases u <;> simp [lag,slot,scratch_mem]

/-- Compile a flow with one return label and rename its stacks. -/
def asRoutine (p : Flow Reg) : Routine Reg p.Lbl Unit := p.code Sum.inl (.inr ())

def invoke {K : Type} [DecidableEq K] (p : Flow Reg) (start : p.Lbl) (σ : Rename Reg K) : Flow K :=
  .call ((asRoutine p).onto σ.map) start (fun _ => .nop)

theorem invoke_exact {K : Type} [DecidableEq K] (p : Flow Reg) (start : p.Lbl)
    (head : p.entry Sum.inl (Sum.inr ()) = Sum.inl start)
    (σ : Rename Reg K) (rest : Store K) {v u : Store Reg} {m : ℕ} (run : Runs p v u m) :
    Runs (invoke p start σ) (σ.embed rest v) (σ.embed rest u) m := by
  have tr := run.trace (P := (asRoutine p).prog) (ι := Sum.inl) (n := .inr ()) (fun _ => rfl)
  rw [head] at tr
  exact Runs.call (k := fun _ : Unit => .nop) (b := 0)
    (Routine.onto_trace σ (asRoutine p) rest tr) Runs.nop

theorem invoke_runs {K : Type} [DecidableEq K] (p : Flow Reg) (start : p.Lbl)
    (head : p.entry Sum.inl (Sum.inr ()) = Sum.inl start)
    (σ : Rename Reg K) (rest : Store K) {v u : Store Reg} {m : ℕ} (h : RunsLE p v u m) :
    RunsLE (invoke p start σ) (σ.embed rest v) (σ.embed rest u) m := by
  obtain ⟨n,hn,run⟩ := h
  exact ⟨n, hn, invoke_exact p start head σ rest run⟩

def mounted (q p : Flow Reg) : Flow Bus :=
  invoke (.seq clean (.seq q (fromMask p))) (Sum.inl (Sum.inl (Sum.inl ()))) wire

variable (I : Input) (j : ℕ) (B : Store Bus)

noncomputable def rest := Cons.staged loop I j (.work .wd) (Points.interpWidth I.n) B
noncomputable def bit := Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))

set_option maxHeartbeats 400000
theorem initial (hb : ∀ x ∈ scratch, B x = List.nil) :
    Points.gridded loop layout I j (.work .wd) (Points.interpWidth I.n) B =
      wire.embed (rest I j B) (loaded (context I j) (limit I) (bit I j)) := by
  unfold Points.gridded bit Points.gridOn
  simp only [Points.pick_length,vertex_card]
  funext x
  cases x with
  | work y =>
    cases y with
    | reg v => cases v <;> first | rfl | exact hb _ (by simp [slot,scratch_mem])
    | _ => rfl
  | _ => rfl

theorem evaluated (hb : ∀ x ∈ scratch, B x = List.nil) (ho : B (.work .out) = List.nil) (W : ℕ) (ts : List ℕ) (num : ℕ → ℤ) :
    Points.Evaluated loop layout lag I j (.work .wd) (.work .out) (Points.interpWidth I.n) B
      (fun i => ts.getD i 0) (fun i => num (ts.getD i 0)) 1 ts.length W
      (wire.embed (rest I j B) (output (context I j) W ts num)) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro x hx
    cases x <;> first | exact False.elim (hx (by decide)) | exact hb _ (lag_mem _)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    unfold layout
    rw [ite_eq_right hx.1,ite_eq_right hx.2]
    split_ifs <;> first | rfl | exact hb _ (by simp [slot,scratch_mem])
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
    | work y =>
      cases y with
      | reg v =>
        cases v with
        | mask => exact False.elim (hm rfl)
        | grid => exact False.elim (hy rfl)
        | z => exact False.elim (hz rfl)
        | a => exact False.elim (ha rfl)
        | b => exact False.elim (hc rfl)
        | d => exact False.elim (hd rfl)
        | e => exact False.elim (he rfl)
        | idx => exact False.elim (hl .cnt rfl)
        | tab => exact False.elim (hl .tab rfl)
        | den => exact False.elim (hl .den rfl)
        | pw => exact False.elim (hl .pw rfl)
        | _ => rfl
      | _ => rfl
    | _ => rfl

end HasseCounting.Stack.SampleSweep
