import MathProofs.DyadicRank.StoredBodyChain
import MathProofs.DyadicRank.StoredBodyFile

/-! Run the walk compiler in the single-bank loop and count all header
installations and all reload, playback and reduction transfers. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredWalk (walks)
variable (s : Shape) (N : Pattern.Host s.n) (a : Fin s.n) (z : Pattern.Weight s.p s.n)

def series := chain (family s N a) z (allocate s (walks N)) (bits s (walks N)) s.screened

theorem series_spec (hp : 0 < s.p) :
    let t := series s N a z
    t.bank.size = capacity s.p s.n (walks N)*bits s (walks N) ∧
    t.result = output s N a z ∧ t.transfers = s.count * bill s.p N := by
  let w := bits s (walks N)
  let b := allocate s (walks N)
  have hw : s.digits ≤ w := le_max_left _ _
  have h := certificate s N a z hp
  obtain ⟨hs,hr,ht⟩ := chain_eq (family s N a) z b w N hw h s.screened (fun _ hq => hq)
  refine ⟨hs.trans (Array.size_replicate ..),hr,ht.trans ?_⟩
  have he : (s.screened.map fun q => moves (instanceAt (family s N a) q)
      (weights q z) b w) = (s.screened.map fun _ => bill s.p N) := by
    refine List.map_congr_left fun q hq => ?_
    let : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
    obtain ⟨_,_,hc,hb⟩ := h q hq
    apply moves_exact (p := s.p) N a (weights q z) b
      ((s.screened_fit hq).2.2.trans_le (Nat.pow_le_pow_right (by decide) hw))
    · rw [← program_cursor q s.p N a]
      exact hc
    · rw [← program_cursor q s.p N a]
      exact hb
  rw [he,List.map_const',List.sum_replicate,smul_eq_mul,s.screened_length]

theorem series_read (hp : 0 < s.p) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (j : Request s.p s.n) :
    Pins.read s.radius (series s N a z).result (position j) = (target N z j,wide s) := by
  rw [(series_spec s N a z hp).2.1]
  exact output_spec s N a z hp hN hz j

namespace Input
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredWalk (Graph)
open StoredWalk.Bucket (span)
open StoredWalk.File (shape weight)
variable {p n M : ℕ} {u d : Bank} {G : Graph n} {g : Pattern.Weight p n}

def staged (p n M : ℕ) (u d : Bank) (i : Fin n) :=
  let r := shape p n M u
  let t := (StoredWalk.Bucket.rows p n M u d).1
  let W := (StoredWalk.Stamp.measure t).1
  chain (family r (StoredWalk.Stamp.recover t) i) (weight M u) (allocate r W) (bits r W) r.screened

theorem staged_eq (h : StoredWalk.File.Valid M u G g) (hd : span (shape p n M u) ≤ d.size)
    (i : Fin n) :
    staged p n M u d i = series (shape p n M u) G i g := by
  obtain ⟨hr,hw,_⟩ := h.read
  simp only [staged,series,(StoredWalk.Bucket.rows_spec h hd).1,hr,hw,
    StoredWalk.Stamp.measure_eq,family,shape,generate_recover]

theorem staged_spec (h : StoredWalk.File.Valid M u G g) (hd : span (shape p n M u) ≤ d.size)
    (hp : 0 < p) (i : Fin n) :
    let r := shape p n M u
    let t := staged p n M u d i
    t.bank.size = capacity p n (walks G)*bits r (walks G) ∧
    t.result = run p n M u d i ∧ t.transfers = r.count * bill p G := by
  dsimp only
  rw [staged_eq h hd,run_eq h hd]
  exact series_spec (shape p n M u) G i g hp

end Input
end DyadicRank.StoredBody
