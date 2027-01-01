import MathProofs.DyadicRank.StoredRamLoad

/-! An arbitrary simple register tape. Forward execution replaces
each consumed instruction by its frame in the same store. The
reverse pass returns the entire adjoint register array. -/
noncomputable section
namespace DyadicRank.StoredRam
open Arena (Word narrow narrow_ok)
open Batch (lt_two_pow)
open Cache.Slots (transfer)
open Tape (Code stacked storage forward)
open Tape.Ram
variable {I : Type} [Fintype I] [DecidableEq I] {q b : ℕ}

def execute (q b : ℕ) (ps : Code I) (j : I) (x : I → ℕ) :=
  let a := addrBits I
  let L := width ps.length
  let m := stage q b ps
  let z := play q a m.1.size (pack b x) m.1 (narrow L 0)
  let r := pack b (fun i => if i = j then 1 else 0)
  let u := drain q a z.1.frames (m.1.size+1) z.1.pos r
  (u.1,m.2+z.1.fee+z.2+u.2+2*Fintype.card I*transfer a b)

def fee (b a l s : ℕ) :=
  let L := width l
  stageCost b a l + (l*upRate b a L+1) + (l+1)*framePort b a L +
    (l*downRate b a L+(L+1)) + 2*s*transfer a b

set_option maxHeartbeats 1000000 in
theorem execute_spec [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I) (hp : SimpleCode ps)
    (j : I) (x : I → ZMod q) :
    let y := execute q b ps j (Tape.Words.regs x)
    Matches y.1 (stacked j ps x).2.1 ∧ y.2 ≤ fee b (addrBits I) ps.length (Fintype.card I) := by
  let a := addrBits I
  let L := width ps.length
  let m := stage q b ps
  have ht : ps.length+1 < 2^L := lt_two_pow _
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  obtain ⟨hm,hl,hc⟩ := stage_spec hq ps
  have hs : m.1.size = ps.length+1 := hm
  have he := play_spec hq (prepareMinus_spec hq).1 a ps hp m.1.size
    (by rw [hs]; exact Nat.lt_succ_self _) (pack b (Tape.Words.regs x)) m.1 (narrow L 0)
    (by rw [hz]; exact hl) (by rw [hz,zero_add]; omega)
  obtain ⟨_,hf,_,hi,hu⟩ := fill_spec hq a ps (pack_spec hq x)
    (m := m.1) (t := []) trivial (narrow L 0) hz
    (by rw [hz,zero_add,hs]; exact Nat.le_succ _) (hs.trans_lt ht)
  let v := fun i => if i = j then (1 : ZMod q) else 0
  have hv : (fun i => if i = j then 1 else 0) = Tape.Words.regs v := by
    funext i
    by_cases h : i = j <;> simp [v,h,Tape.Words.regs,ZMod.val_one'' (Fact.out : q.Prime).ne_one]
  have len : (forward ps x []).2.length = ps.length := (storage ps x []).2.1
  obtain ⟨hr,hd⟩ := drain_spec hq a _ hf (m.1.size+1)
    (by rw [len,hs]; omega) _ hi (pack_spec hq v) 0
  rw [len] at hd
  dsimp only [execute]
  rw [he,hv]
  exact ⟨hr,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add hc.le hu) _) hd) _⟩

end DyadicRank.StoredRam
