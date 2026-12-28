import MathProofs.DyadicRank.MomentWidthBoard
import MathProofs.DyadicRank.MomentWidthAddress

/-! Collect the routing, prime bank and tree coefficients. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct
open Cache.Slots.Deferred (rowBits)
open Arena Route Sparse

def node (h w s : ℕ) :=
  2*arcCap h w+(h+1)*vote h s+(h+4)*board h s*7+(h+1*(h+1))

def header (h w s : ℕ) := 4*board h 0+((s+1+h)*2+2)+traffic w

def archive (h e s : ℕ) :=
  let w := wordCap h e
  ((h+1)*((4*h+2)+(2*h+1))+4)*traffic w + bank h + (h*node h w s+4*header h w s)

theorem node_bound (n e r : ℕ) :
    nodeRow n (word n e) r ≤ node (bits n) (wordCap (bits n) (bits e)) (bits r) := by
  have ha := arc_digits n e
  have hd := height_digits n
  have hv := vote_bound n r
  have hb := divisor_bound n r
  have hl : Cache.bits (limit (Fin n)) ≤ bits n+1 := limit_digits n
  unfold nodeRow node rowBits
  gcongr

theorem header_bound (n e r : ℕ) :
    headerRow n (word n e) r ≤ header (bits n) (wordCap (bits n) (bits e)) (bits r) := by
  have hb := empty_bound n
  have hr : Nat.clog 2 (r+1) ≤ bits r+1 := Nat.le_succ (bits r)
  have hl := limit_log n
  have hw := arena_digits n e
  unfold headerRow header traffic
  gcongr

theorem archive_bound (n e r : ℕ) :
    saveRow n (word n e) r ≤ archive (bits n) (bits e) (bits r) := by
  have hd := height_digits n
  have hw := arena_digits n e
  have hp := bank_bound n
  have ha := node_bound n e r
  have hb := header_bound n e r
  dsimp only [saveRow,archive,routingRow,rowFee,traffic,treeRow]
  gcongr

end DyadicRank.MomentWidth
