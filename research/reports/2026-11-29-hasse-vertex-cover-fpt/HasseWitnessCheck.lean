import HasseStepActions
import HasseCallProjection

/-! A witness supplies no labels, snapshots, return values, total clock
or schedule. Each item reports either the actions of one instruction
or three phase lengths at a checked interpolation entry. Literal
instructions are allowed everywhere, including inside interpolation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev PC := Option (Label pairedBody.Lbl)

inductive Item
  | one (code : ℕ)
  | visit (index acc grid production reconstruction : ℕ)

def cost : Item → ℕ
  | .one _ => 1
  | .visit _ _ g p r => g+p+r

def ticks (xs : List Item) := (xs.map cost).sum

def price (I : Input) (d : Cut) (g p r : ℕ) : Bool :=
  let t := durations I d
  g == t.grid && p == t.production && r == t.reconstruction

def entry (I : Input) (d : Cut) (pc : PC) (v : Replay.Cells Bus) :=
  atCall pairedSite I d (0,pc,v) && d.acc == partialSum I d.index

theorem entry_iff (I : Input) (d : Cut) (pc : PC) (v : Replay.Cells Bus) :
    entry I d pc v = true ↔
      ((pc = some pairedSite.beginAt ∧ Valid I d) ∧ Replay.store v = before I d) ∧
        d.acc = Loop.subtotal I d.index := by
  rw [entry, Bool.and_eq_true, atCall_iff, beq_iff_eq, partialSum_eq]
  exact ⟨fun h => ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩,
    fun h => ⟨⟨⟨⟨rfl, h.1.1.1⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩⟩

def resume (I : Input) (d : Cut) (v : Replay.Cells Bus) :=
  Replay.write (.work .out) (resultWord I d) v

theorem resume_eq (I : Input) (d : Cut) (v : Replay.Cells Bus)
    (start : Replay.store v = before I d) : Replay.store (resume I d v) = afterCall I d := by
  rw [resume, Replay.store_write, start, afterCall]

/-- Stop only at the end of the supplied list, with the exact output
and all other stacks empty. A step past halt always fails. -/
def checkFrom (I : Input) (y : List Bool) : List Item → PC → Replay.Cells Bus → Bool
  | [], pc, v => Replay.accepts (0, pc, v) y
  | .one _ :: _, none, _ => false
  | .one z :: xs, some l, v =>
    let q := pairedCode l
    let u := Replay.issue q v
    z == Replay.Actions.stamp q (Replay.store v) && checkFrom I y xs u.1 u.2
  | .visit i a g p r :: xs, pc, v =>
    let d : Cut := ⟨0,i,a⟩
    entry I d pc v && price I d g p r &&
      checkFrom I y xs (some pairedSite.next) (resume I d v)

def validate (I : Input) (y : List Bool) (xs : List Item) :=
  checkFrom I y xs (some .header) (Replay.initial Private (encodeInput I))

/-- Use the *supplied* lengths here. No call clock occurs in the
meaning of a witness. The phase and caller words are observed on
the source and destination of every actual step. -/
def spans (I : Input) (d : Cut) (g p r : ℕ) : Blocks Event :=
  let saved := caller (before I d)
  [(g, constantEvent .grid saved), (p, constantEvent .production saved),
    (r, constantEvent .reconstruction saved)]

def Describes (I : Input) (y : List Bool) :
    List Item → PC → Store Bus → List PairedEdge → Prop
  | [], pc, s, es => pc = none ∧ s = slots [] [] [] y ∧ es = []
  | .one _ :: _, none, _, _ => False
  | .one z :: xs, some l, s, es =>
    z = Replay.Actions.stamp (pairedCode l) s ∧
    ∃ (j : PC) (t : Store Bus) (tail : List PairedEdge),
      es = (cfg (some l) s, cfg j t) :: tail ∧
      Turing.TM2.step (fun x => compile (pairedCode x)) (cfg (some l) s) = some (cfg j t) ∧
      Describes I y xs j t tail
  | .visit i a g p r :: xs, pc, s, es =>
    let d : Cut := ⟨0,i,a⟩
    (((pc = some pairedSite.beginAt ∧ Valid I d) ∧ s = before I d) ∧
      a = Loop.subtotal I i) ∧
    ∃ body tail, es = body ++ tail ∧
      Replay.Linked pairedCode (cfg pc s) body (cfg (some pairedSite.next) (afterCall I d)) ∧
      body.map observeEdge = decode (spans I d g p r) ∧
      Describes I y xs (some pairedSite.next) (afterCall I d) tail

end HasseCounting.Stack.SampleSweep.Segment.Witness
