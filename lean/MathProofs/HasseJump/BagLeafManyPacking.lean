import MathProofs.HasseJump.BagLeafManySupport
import MathProofs.HasseJump.BagLeafManyCount
import MathProofs.HasseJump.BagLeafWeaveProject

/-! # Packing the actual output of an arbitrary number of inputs -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

variable {m n : ℕ}

def config (c : Scan m n) : Config n :=
  ⟨c.graph,c.site.area,∅,∅,c.site.out,c.price,c.k+1⟩

structure Entry (m n : ℕ) where
  bag : Area n
  seen : Area n
  slots : Fin m → Slot n
  head : Head n

def rowOf (v : Entry m n) : Label m n := ⟨v.bag,v.seen,v.slots,v.head.target⟩

/-- Only the sum of the charges affects rounding and output generation. -/
def cell (v : Entry m n) : Cell n :=
  ⟨v.bag,v.seen,some (.tip ∅ (∑ i, load (v.slots i))),none,v.head⟩

def zero : Entry m n := ⟨∅,∅,fun _ => none,.tip ∅ 0⟩

def PackedAt (c : Scan m n) (v : Entry m n) :=
  Interior.Bounded (config c) (cell v) ∧
    Edit.Packed (config c) v.head (Edit.room c.site.out (cell v))

def Proved (c : Scan m n) (v : Entry m n) :=
  PackedAt c v ∧ Found c (alphabet (config c)) (rowOf v)

variable {c : Scan m n} {v x y : Entry m n}

theorem zero_packed (c : Scan m n) : PackedAt c zero := by
  have e : cell (zero : Entry m n) =
      ⟨∅,∅,some (.tip ∅ 0),none,.tip ∅ 0⟩ := by simp [cell,zero,load]
  rw [PackedAt,e]
  exact ⟨⟨subset_rfl,(blank_bound (config c)).face,blank_ready (config c),
    (blank_bound (config c)).layer⟩,Edit.empty (config c)⟩

theorem listed (h : PackedAt c v) : (rowOf v).target ∈ alphabet (config c) :=
  List.mem_map.mpr ⟨v.head,Edit.generated h.2 (empty_subset _)
    (by change Edit.room (config c).outgoing (cell v) + Edit.gap ∅ (mask (cell v).out) ≤ _
        rw [h.1.face]; exact Edit.room_bound _ _) le_rfl,rfl⟩

theorem sent (c : Scan m n) (v x : Entry m n) :
    (keep v.bag c.site.out (cell x)).map Head.target = Many.send c.site (rowOf v) (rowOf x) := by
  by_cases e : x.seen ∩ c.site.out ⊆ v.bag <;> simp [keep,active,Many.send,cell,rowOf,e]

theorem output_eq (c : Scan m n) (v x y : Entry m n) :
    rawTarget (config c) (cell v) (cell x) (cell y) =
      Many.raw c.site (rowOf v) (rowOf x) (rowOf y) (Many.charge c (rowOf v)) := by
  unfold rawTarget Many.raw
  rw [← sent,← sent]
  simp only [amountOut,rounded,Interior.raw,Many.charge,Label.debt,config,cell,rowOf,load,
    Nat.add_zero]

theorem packed_step (g : graphOK (config c) (cell v) (cell x) (cell y))
    (fit : v.bag.card + ∑ i, load (v.slots i) ≤ c.k+1)
    (eq : v.head = output (config c) (cell v) (cell x) (cell y))
    (l : PackedAt c x) (r : PackedAt c y) :
    PackedAt c v ∧ Raises (rawTarget (config c) (cell v) (cell x) (cell y)) v.head.target ∧
      Raises v.head.target (rawTarget (config c) (cell v) (cell x) (cell y)) := by
  have cap : (cell v).bag.card + load (cell v).fst + load (cell v).snd ≤ (config c).cap := by
    simpa only [cell,config,load,Nat.add_zero] using fit
  have a := rounded_spec (S := c.site.out) (c.price (v.bag ∩ c.site.out)) cap
  have b := send_spec (price := c.price) (C := v.bag ∩ c.site.out)
    (x := keep v.bag c.site.out (cell x)) (y := keep v.bag c.site.out (cell y))
    (Nat.le_trans (Nat.le_add_right _ _) a.2.2) a.2.1
    (keep_ready (c := config c) l.1.ready) (keep_ready (c := config c) r.1.ready)
  have ready : Ready c.price (c.k+1) v.head := by rw [eq]; exact b.1
  refine ⟨⟨next_layer g eq ready l.1 r.1,Edit.combine g eq ready l.1 r.1 l.2 r.2⟩,?_⟩
  rw [eq]
  exact b.2

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
