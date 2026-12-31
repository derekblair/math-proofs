import MathProofs.DyadicRank.StoredReserveTrace
import MathProofs.DyadicRank.StoredChoiceFeed

/-! Sequence adaptive commands on the same plan. A block computes
its local bit offset by the old bounded seek. Its transfer rate is
additional to the local prices, which already include that seek. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredReserve (Files Program localRun accessFee)
open MomentPacked (view edit)
open MomentPacked.Cursor (index index_eq seek seek_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (field_end)
variable {ws : List ℕ} {m w : ℕ} {R S : Type}

def chain : Program ws R → (R → Program ws S) → Program ws S
  | .done x, h => h x
  | .read t j b e next, h => .read t j b e (fun x => chain (next x) h)
  | .write t j b e x next, h => .write t j b e x (chain next h)

theorem chain_run (A : ℕ) (p : Program ws R) (h : R → Program ws S) (f : Files ws) :
    localRun A (chain p h) f =
      let x := localRun A p f
      let y := localRun A (h x.1) x.2.1
      (y.1,y.2.1,x.2.2+y.2.2) := by
  induction p generalizing f with
  | done v => simp only [chain,localRun,Nat.zero_add]
  | read i j b e next ih => simp only [chain,localRun,ih,Nat.add_assoc]
  | write i j b e x next ih => simp only [chain,localRun,ih,Nat.add_assoc]

structure Block (ws : List ℕ) (m w : ℕ) where
  slot : Fin ws.length
  room : 0+m*w ≤ ws[slot.val]

namespace Block

def rate (s : Block ws m w) (A : ℕ) := accessFee A ws.length s.slot.val w

def offset (s : Block ws m w) (i : Fin m) :=
  index (seek (bits ws[s.slot.val]) 0 w i).1

theorem offset_eq (s : Block ws m w) (i : Fin m) : s.offset i = 0+i.val*w := by
  have h := ((Nat.le_add_right _ w).trans ((field_end 0 w i.isLt).trans s.room)).trans_lt
    (lt_two_pow _)
  simp only [offset,seek_eq,index_eq h]

theorem within (s : Block ws m w) (i : Fin m) : s.offset i + w ≤ ws[s.slot.val] := by
  rw [offset_eq]
  exact (field_end 0 w i.isLt).trans s.room

def get (s : Block ws m w) (i : Fin m) : Program ws (Word w) :=
  .read s.slot (s.offset i) w (s.within i) Program.done

def put (s : Block ws m w) (i : Fin m) (x : Word w) : Program ws Unit :=
  .write s.slot (s.offset i) w (s.within i) x (.done ())

theorem get_run (s : Block ws m w) (A : ℕ) (i : Fin m) (f : Files ws) :
    localRun A (s.get i) f = (view 0 m w (f s.slot) i,f,s.rate A) := by
  simp only [get,localRun,offset_eq,Nat.add_zero,view,rate]

theorem put_run (s : Block ws m w) (A : ℕ) (i : Fin m) (x : Word w) (f : Files ws) :
    localRun A (s.put i x) f =
      ((),Function.update f s.slot (edit 0 i x (f s.slot)),s.rate A) := by
  simp only [put,localRun,offset_eq,Nat.add_zero,edit,rate,StoredReserve.replace]

end Block
end DyadicRank.StoredTranslate
