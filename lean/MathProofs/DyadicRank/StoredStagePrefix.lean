import MathProofs.DyadicRank.StoredStageStream

/-! After i writes the dirty suffix is exactly what the reference
copy would see after i writes. The execution does not inspect that
reference store. The counted transfers include the final stop. -/
noncomputable section
namespace DyadicRank.StoredStage
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache.Slots.Deferred (advance advance_spec)
open Tape (Code)
open Tape.Ram (Store Loaded addrBits framePort instruction halt writeRate)
open StoredBatch.Packed (access stride stop)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {A k n b : ℕ}

def fee (A n b a l : ℕ) :=
  l*writeRate b a (bits n)+framePort b a (bits n)+(l+1)*access A n (stride b a)

theorem stream_spec (ha : stop k n (stride b (addrBits I)) < 2^A)
    (m : Store I b) (neg : Word b) (a : Bank) (ps : Code I) (i : Word (bits n)) (c : ℕ)
    (hl : Loaded neg m i.val ps) (hn : i.val+ps.length+1 = n) :
    stream A k n neg ps i (prefixBank A k n m a i.val) c =
      (prefixBank A k n m a n,c+fee A n b (addrBits I) ps.length) := by
  induction ps generalizing i c with
  | nil =>
    rw [Loaded] at hl
    have he : i.val+1 = n := hn
    have hr := extend ha m a i (by omega) (halt I b) hl
    rw [he] at hr
    rw [stream,hr]
    simp only [fee,List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.one_mul,Nat.add_assoc]
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hn
    rw [Loaded] at hl
    obtain ⟨hv,ht⟩ := hl
    have hr := extend ha m a i (by omega) (instruction neg j g) hv
    let u := advance (bits n) i.val 1
    obtain ⟨hc,hu⟩ := advance_spec (L := bits n) (x := i.val) (y := 1)
      ((show i.val+1 ≤ n by omega).trans_lt (lt_two_pow n))
    have hpos : u.1.val = i.val+1 := hu
    have hcost : u.2 = bits n := congrArg Prod.snd hc
    let d := c+(framePort b (addrBits I) (bits n)+u.2+2)+access A n (stride b (addrBits I))
    have hs := ih u.1 d (by rw [hpos]; exact ht) (by rw [hpos]; omega)
    rw [hpos] at hs
    rw [stream,hr]
    refine hs.trans (Prod.ext rfl ?_)
    dsimp only [d,fee,writeRate,List.length_cons]
    rw [hcost]
    ring

end DyadicRank.StoredStage
