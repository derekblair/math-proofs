import MathProofs.DyadicRank.StoredBodyMoves

/-! Transfers on the shared bank, including the four installed header
words per record, the reloads, both sweeps, the requested reads and
the final reduction. The separate field allowance is six per gate. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredReuse.Machine (run transfers)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p q w : ℕ}

def moves (c : Plan q) (v : Weight q) (b : Bank) (w : ℕ) :=
  4*c.body.length + (run (schedule c v) b w).moves + (finish c v b w).2

def bill (p : ℕ) (N : Pattern.Host n) :=
  let m := (p+2)*n
  let g := size p N
  let z := (p+1)*StoredWalk.active N
  4*g + (partitions p).length*(19*g + 2*z + 2 + 5*m) + copies p n

theorem moves_exact [NeZero q] (N : Pattern.Host n) (a : Fin n) (v : Weight q) (b : Bank)
    (hq : q < 2^w) (hc : cells p N < 2^w) (hb : cells p N*w ≤ b.size) :
    moves (program q p N a) v b w = bill p N := by
  rw [← program_cursor q p N a] at hc hb
  have h := supplied_program q p N a
  obtain ⟨hl,hr,hz⟩ := program_counts q p N a
  rw [moves,round_moves _ _ h hq hc hb,(finish_spec _ _ b h hq hc hb).2.1,
    transfers,hl,hr,hz,count]
  change 4*size p N + (partitions p).length*
    (10*size p N + 9*size p N + 2*((p+1)*StoredWalk.active N) + 2 +
      2*((p+2)*(2*n)) + (p+2)*n) + copies p n = _
  unfold bill
  ring

def service (p : ℕ) (N : Pattern.Host n) :=
  bill p N + (partitions p).length * (6*size p N)

theorem service_le (p : ℕ) (N : Pattern.Host n) :
    service p N ≤ (1+6*p.factorial)*cells p N + copies p n := by
  have hs : (p+1)*StoredWalk.active N ≤ size p N :=
    (Nat.mul_le_mul_right _ (show p+1 ≤ p+2 by omega)).trans (Nat.le_add_left _ _)
  have he : cells p N = 1 + 4*((p+2)*n) + 6*size p N := by
    unfold cells first width
    ring
  have hm : 19*size p N + 2*((p+1)*StoredWalk.active N) + 2 + 5*((p+2)*n) +
      6*size p N ≤ 6*cells p N := by omega
  have h := Nat.mul_le_mul (partitions_le p) hm
  unfold service bill
  dsimp only
  rw [Nat.mul_add (partitions p).length _ (6*size p N),
    Nat.mul_left_comm p.factorial 6,← Nat.mul_assoc 6] at h
  rw [Nat.add_mul 1 (6*p.factorial),Nat.one_mul]
  omega

end DyadicRank.StoredBody
