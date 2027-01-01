import MathProofs.DyadicRank.FlatInPlacePut

/-! A command reads the old directory twice to plan a put.
Keep the live count for the backward move. The second cost counter
counts pushes, separately from the scan, move and editor probes. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {m c w : ℕ} {b : Bank} {a : Pool m c} {t : Demand}

structure Plan where
  slots : ℕ
  bits : ℕ
  live : ℕ
  probes : ℕ

def survey (v : State) (w : ℕ) : Plan :=
  let j := findGap 0 v.bits v.data v.slots 0
  let z := tally 0 v.bits v.data v.slots
  ⟨max v.slots (j.1+1),max v.bits (z.1+w),z.1,j.2+z.2⟩

def issue (v : State) (p : Plan) (x : Word w) :=
  let r := write v.slots v.bits p.slots p.bits p.live v.data x
  (r.1,p.probes+r.2,stop 0 p.slots p.bits-v.data.size)

def edit (v : State) : Op → (Option ℕ × State) × ℕ × ℕ
  | .put w x => issue v (survey v w) x
  | .drop i =>
    let r := retire 0 v.slots v.bits v.data i
    ((none,{v with data := r.1.2}),r.2,0)

def span (v : State) := stop 0 v.slots v.bits
def rate (m c : ℕ) := 4*stop 0 m c+editLimit m c
def Valid (v : State) (t : Demand) :=
  ∃ a : Pool v.slots v.bits, Image 0 a v.data ∧ Matches a t

theorem survey_eq (h : Image 0 a b) (g : Matches a t) (w : ℕ) :
    survey ⟨m,c,b⟩ w =
      ⟨max m (t.gap+1),max c (t.used+w),t.used,a.scanCost⟩ := by
  simp only [survey,h.gap_eq,h.tally_eq le_rfl,Pool.scanCost,g.gap,g.size]

theorem rate_mono {s d : ℕ} (hm : m ≤ s) (hc : c ≤ d) : rate m c ≤ rate s d := by
  have hu : cursorWidth c ≤ cursorWidth d := Nat.clog_mono_right 2 (Nat.succ_le_succ hc)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Online.span_mono hm hc))
    (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hm hu)) (Nat.mul_le_mul_left 2 hc))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
