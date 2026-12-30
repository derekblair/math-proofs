import MathProofs.DyadicRank.StoredSourceScan

/-! Exact simulation on all target banks, even before assuming
the target has enough space. Validated sources stop on the last
available step, including the one-word case. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache.Slots.Deferred (advance advance_spec)
open Tape (Code)
open Tape.Ram (addrBits framePort instruction SimpleCode)
open StoredBatch.Packed (replace)
open StoredStage (stream)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {A k b n : ℕ} {src : Bank}

set_option maxHeartbeats 1200000 in
theorem scan_spec (ha : k+n*width (addrBits I) < 2^A) (B l : ℕ) (neg : Word b)
    (ps : Code I) (i : Word (bits n)) (d : Bank) (c : ℕ)
    (hn : i.val+ps.length+1 = n) (hs : Saved k n src i.val ps) (hp : SimpleCode ps) :
    let y := scan I A k B l n neg src (ps.length+1) i d c
    let z := stream B l n neg ps i d c
    y.1 = z.1 ∧ y.2 = z.2+(ps.length+1)*unitFee A n (width (addrBits I)) := by
  induction ps generalizing i d c with
  | nil =>
    rw [List.length_nil] at hn
    have hi : i.val < n := by omega
    rw [Saved] at hs
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul,scan,get_eq_word ha i hi src,
      hs hi,expand_end,stream]
    exact ⟨by trivial,by trivial⟩
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hn
    have hi : i.val < n := by omega
    rw [Saved] at hs
    let e := advance (bits n) i.val 1
    have he : e.1.val = i.val+1 := (advance_spec (L := bits n) (x := i.val) (y := 1)
      ((show i.val+1 ≤ n from hi).trans_lt (lt_two_pow n))).2
    let r := replace B l n i (instruction neg j g) d
    let t := c+(framePort b (addrBits I) (bits n)+e.2+2)+r.2
    obtain ⟨hy,hc⟩ := ih e.1 r.1 t (by rw [he]; omega) (by rw [he]; exact hs.2)
      (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    have hg : Tape.Ram.Simple g := hp (j,g) List.mem_cons_self
    dsimp only
    rw [List.length_cons,scan,stream]
    simp only [get_eq_word ha i hi src,hs.1 hi,
      expand_gate neg j g hg]
    have nextFee (x l u : ℕ) : x+l*u+u = x+(l+1)*u := by ring
    exact ⟨hy,(congrArg (· + unitFee A n (width (addrBits I))) hc).trans (nextFee _ _ _)⟩

end DyadicRank.StoredSource
