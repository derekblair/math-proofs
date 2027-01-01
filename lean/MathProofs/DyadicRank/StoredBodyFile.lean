import MathProofs.DyadicRank.StoredBodyRoom
import MathProofs.DyadicRank.StoredBucketCost

/-! The original bit file supplies the signed weights and compact rows.
Choose vertex zero for padding whenever it exists. There are no pins
and the total is zero for an empty host. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredWalk (Graph)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
namespace Input
open StoredWalk.Bucket (span)
open StoredWalk.File (shape weight)
variable {p n M : ℕ} {u b : Bank} {N : Graph n} {z : Pattern.Weight p n}

def run (p n M : ℕ) (u b : Bank) (a : Fin n) :=
  let s := shape p n M u
  let t := (StoredWalk.Bucket.rows p n M u b).1
  let W := (StoredWalk.Stamp.measure t).1
  frame (family s (StoredWalk.Stamp.recover t) a) (weight M u) (allocate s W) (bits s W)

def answer (p n M : ℕ) (u b : Bank) (j : Request p n) : ℤ :=
  if hn : 0 < n then
    (Pins.read (shape p n M u).radius (run p n M u b ⟨0,hn⟩) (position j)).1
  else 0

theorem generate_recover (p : ℕ) (N : Graph n) (a : Fin n) :
    generate p (StoredWalk.Stamp.recover (StoredWalk.Stamp.compact N)) a = generate p N a := by
  have hj : StoredWalk.jobs (StoredWalk.Stamp.recover (StoredWalk.Stamp.compact N)) =
      StoredWalk.jobs N := by
    funext x
    simp only [StoredWalk.jobs,StoredWalk.group,StoredWalk.hits,StoredWalk.scan,
      StoredWalk.Stamp.row_recover]
  simp only [generate,formula,StoredWalk.work,hj]

theorem run_eq (h : StoredWalk.File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size)
    (a : Fin n) :
    run p n M u b a = output (shape p n M u) N a z := by
  obtain ⟨hr,hw,_⟩ := h.read
  simp only [run,output,(StoredWalk.Bucket.rows_spec h hb).1,hr,hw,
    StoredWalk.Stamp.measure_eq,family,shape,generate_recover]

theorem answer_eq (h : StoredWalk.File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size)
    (hp : 0 < p) (j : Request p n) : answer p n M u b j = target N z j := by
  unfold answer
  split
  · rename_i hn
    rw [run_eq h hb]
    have he := output_spec (shape p n M u) N ⟨0,hn⟩ z hp h.read.2.2.1 h.bound j
    have hf := congrArg Prod.fst he
    exact hf
  · rename_i hn
    have he : Raw.maps (Pattern.edges p) N true = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f _
      have := (f none).isLt
      omega
    cases j with
    | none => simp [target,he,Raw.mass]
    | some j => have := j.2.isLt; omega

def solve (p n M : ℕ) (u : Bank) :=
  answer p n M u (Array.replicate (span (shape p n M u)) 0)

theorem solve_spec (h : StoredWalk.File.Valid M u N z) (hp : 0 < p) :
    solve p n M u none = Raw.mass (Raw.maps (Pattern.edges p) N true) z ∧
      ∀ j, solve p n M u (some j) = Pattern.target N z j :=
  ⟨answer_eq h (by simp) hp none,fun j => answer_eq h (by simp) hp (some j)⟩

end Input
end DyadicRank.StoredBody
