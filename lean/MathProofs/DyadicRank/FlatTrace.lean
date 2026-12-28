import MathProofs.DyadicRank.FlatInsert
import MathProofs.DyadicRank.FlatRetire
import MathProofs.DyadicRank.CompactSize

/-! The run continues after failures. Its flag records whether all
puts succeeded. Releases are allowed even at empty or invalid indices. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Slab (Bank)
variable {m c k : ℕ} {a : Pool m c} {b : Bank}

def play (k m c : ℕ) : Bank → List Op → (Bool × Bank) × ℕ
  | b, [] => ((true,b),0)
  | b, .put _ x :: ops =>
    let t := insert k m c b x
    let u := play k m c t.1.2 ops
    ((t.1.1.isSome && u.1.1,u.1.2),t.2+u.2)
  | b, .drop i :: ops =>
    let t := retire k m c b i
    let u := play k m c t.1.2 ops
    (u.1,t.2+u.2)

def probes : Pool m c → List Op → ℕ
  | _, [] => 0
  | a, .put w x :: ops => (a.insert x).2 + probes (step a (.put w x)) ops
  | a, .drop i :: ops => (a.retire i).2 + probes (step a (.drop i)) ops

theorem Image.play_spec (h : Image k a b) (ops : List Op) :
    let t := play k m c b ops
    (t.1.1 = true ↔ accepts a ops) ∧ t.2 = probes a ops ∧ Changed k b t.1.2 (run a ops) := by
  induction ops generalizing a b with
  | nil =>
    rw [play,probes]
    exact ⟨iff_of_true rfl trivial,rfl,h.idle⟩
  | cons op ops ih =>
    cases op with
    | put w x =>
      obtain ⟨hr,ht,e⟩ := h.insert_eq x
      obtain ⟨ha,hp,f⟩ := ih e.image
      rw [play,probes]
      refine ⟨?_,congrArg₂ Nat.add ht hp,⟨f.image,e.frame.trans f.frame⟩⟩
      have hs (z : Option ℕ) : z.isSome = true ↔ z ≠ none := by cases z <;> simp
      simp only [Bool.and_eq_true,hr,hs,accepts]
      exact and_congr_right fun _ => ha
    | drop i =>
      obtain ⟨_,ht,e⟩ := h.retire_eq i
      obtain ⟨ha,hp,f⟩ := ih e.image
      rw [play,probes,accepts]
      exact ⟨ha,congrArg₂ Nat.add ht hp,⟨f.image,e.frame.trans f.frame⟩⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
