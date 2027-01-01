import MathProofs.DyadicRank.StoredArenaLayout
import MathProofs.DyadicRank.TileController

/-! Compute the intervals before changing the backing bank. A missing
word means overflow and propagates all the way to the last comparison.
The eight requests can use a fixed register for each pair of endpoints. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Arena (Word)
open MomentPacked.Cursor (index index_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open StoredArena (start)
variable {A k cap i : ℕ} {ws : List ℕ}

abbrev Span (A : ℕ) := Option (Word A) × Option (Word A)

structure Plan (A : ℕ) where
  spans : List (Span A)
  stop : Option (Word A)
  fee : ℕ

/-- Read a tagged length, save two tagged words, dispatch and check
the input tags and carry. The adder itself is charged separately. -/
def moves (A : ℕ) := 3*(A+1)+4

def plan (A : ℕ) : List ℕ → Option (Word A) → Plan A
  | [], c => ⟨[],c,1⟩
  | w::ws, c =>
    let t := addAddr c (addr A w)
    let z := plan A ws t.1
    ⟨(c,t.1)::z.spans,z.stop,t.2+moves A+z.fee⟩

theorem plan_eq (A k : ℕ) (ws : List ℕ) :
    let z := plan A ws (addr A k)
    z.stop = addr A (k+ws.sum) ∧ z.spans.length = ws.length ∧
      z.fee = ws.length*(A+moves A)+1 := by
  induction ws generalizing k with
  | nil => simp [plan]
  | cons w ws ih =>
    obtain ⟨he,hl,hc⟩ := ih (k+w)
    refine ⟨?_,?_,?_⟩
    · simp only [plan,addAddr_eq,he,List.sum_cons,Nat.add_assoc]
    · simp only [plan,addAddr_eq,hl,List.length_cons]
    · simp only [plan,addAddr_eq,hc,List.length_cons,Nat.succ_mul]
      omega

theorem plan_at (A k : ℕ) (hi : i < ws.length) :
    (plan A ws (addr A k)).spans[i]? =
      some (addr A (start k ws i),addr A (start k ws i+ws[i])) := by
  induction ws generalizing k i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [plan,addAddr_eq,start]
    | succ i =>
      have hj : i < ws.length := by simpa using hi
      simpa only [plan,addAddr_eq,List.getElem?_cons_succ,start,List.take_succ_cons,
        List.sum_cons,Nat.add_assoc,List.getElem_cons_succ] using ih (k+w) hj

/-- Even an overflow runs the comparison, with a zero dummy operand. -/
def checkEnd (cap : ℕ) (c : Option (Word A)) :=
  let t := TileController.below A cap (index c)
  (c.isSome && !t.1,t.2+2)

theorem checkEnd_eq (hc : cap < 2^A) (x : ℕ) :
    checkEnd cap (addr A x) = (decide (x ≤ cap),A+2) := by
  by_cases h : x < 2^A
  · rw [checkEnd,index_eq h,TileController.below_spec A cap x hc h]
    rw [addr,ite_eq_left h]
    by_cases hb : x ≤ cap
    · rw [decide_eq_true hb,decide_eq_false (not_lt.mpr hb)]
      rfl
    · rw [decide_eq_false hb,decide_eq_true (lt_of_not_ge hb)]
      rfl
  · have he : addr A x = none := by simp [addr,h]
    have hz : index (none : Option (Word A)) = 0 :=
      Arena.narrow_ok _ _ (Nat.two_pow_pos _)
    rw [he,checkEnd,hz,TileController.below_spec A cap 0 hc (Nat.two_pow_pos _)]
    simp [show ¬ x ≤ cap by omega]

def checkFee (A m : ℕ) := m*(A+moves A)+1+(A+2)

theorem check_spec (hc : cap < 2^A) (ws : List ℕ) (k : ℕ) :
    let z := plan A ws (addr A k)
    let g := checkEnd cap z.stop
    g.1 = decide (k+ws.sum ≤ cap) ∧ z.fee+g.2 = checkFee A ws.length := by
  obtain ⟨he,_,hf⟩ := plan_eq A k ws
  dsimp only
  rw [he,checkEnd_eq hc,hf]
  exact ⟨rfl,rfl⟩

end DyadicRank.StoredReserve
