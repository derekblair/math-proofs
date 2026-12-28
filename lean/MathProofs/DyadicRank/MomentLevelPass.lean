import MathProofs.DyadicRank.MomentLevelAddressTable
import MathProofs.DyadicRank.MomentLevelTraffic

/-! Each level scans the raw occurrences. Only the filtered rows
pass through the dictionaries and the final membership panel. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset
open Route (Input)
open Batch (bits)
open Cache.Slots (transfer)
variable {n : ℕ}

/-- Two ID transfers, two address reads, comparison and a branch.
Use the same allowance once per row for starting and ending it. -/
def rate (h : ℕ) := 2*transfer h h + 2*transfer h (h+1) + (h+1) + 1

def scan (n e h : ℕ) := addressFee n h * transfer h h + (n+e)*rate h

def pass (o : Order (Fin n)) (N : Input n) (j : ℕ) :=
  let a := addresses j o.vertices
  let b := pack (layer N a.1)
  let h := bits n
  (b.1,a.2*transfer h h+(n+Arena.entries N)*rate h+b.2)

theorem pass_eq (o : Order (Fin n)) (N : Input n) (j : ℕ) :
    (pass o N j).1 = sheet o N j := by
  simp only [pass,(addresses_spec j o).1,sheet]

theorem level_le (o : Order (Fin n)) : depth o ≤ bits n := by
  rw [Arena.depth_eq]
  exact MomentWidth.height_digits _

theorem pass_cost (o : Order (Fin n)) (N : Input n) {j : ℕ} (hj : j < depth o) :
    (pass o N j).2 ≤ scan n (Arena.entries N) (bits n) +
      packPrice n (Arena.entries (layer N (address j o.vertices))) (bits n) := by
  have he := hj.le.trans (level_le o)
  obtain ⟨ha,hc⟩ := addresses_spec j o
  have hl : (addresses j o.vertices).2 ≤ addressFee n (bits n) := by
    refine hc.trans ?_
    unfold addressFee
    gcongr
  dsimp only [pass]
  rw [ha]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
    (pack_bound _ le_rfl)

theorem pack_split (n e h : ℕ) :
    packPrice n e h = n*packPrice 1 0 h + e*packPrice 0 1 h := by
  unfold packPrice MomentTwin.findPrice MomentTwin.namePrice MomentTwin.transposePrice
  ring

def directory (o : Order (Fin n)) (N : Input n) : (ℕ → Sheet n) × ℕ :=
  (fun j => if j < depth o then (pass o N j).1 else ⟨id,.nil⟩,
    ∑ j ∈ range (depth o), (pass o N j).2)

theorem directory_ok (o : Order (Fin n)) (N : Input n) :
    Covers N (directory o N).1 (depth o) o.vertices := by
  intro j hj x _
  simp only [directory,ite_eq_left hj,pass_eq,read_sheet]

def charge (n e h : ℕ) :=
  h*(scan n e h + n*packPrice 1 0 h) + e*packPrice 0 1 h

theorem directory_cost (o : Order (Fin n)) (N : Input n) :
    (directory o N).2 ≤ charge n (Arena.entries N) (bits n) := by
  let h := bits n
  let f := fun j => Arena.entries (layer N (address j o.vertices))
  let base := scan n (Arena.entries N) h + n*packPrice 1 0 h
  have he (j : ℕ) (hj : j ∈ range (depth o)) :
      (pass o N j).2 ≤ base + f j * packPrice 0 1 h := by
    refine (pass_cost o N (mem_range.mp hj)).trans_eq ?_
    change _ + packPrice n (f j) h = _
    rw [pack_split n (f j) h,← Nat.add_assoc]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul,← Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (level_le o))
    (Nat.mul_le_mul_right _ (total_kept o N))

end DyadicRank.MomentLevel
