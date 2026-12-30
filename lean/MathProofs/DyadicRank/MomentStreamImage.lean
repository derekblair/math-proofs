import MathProofs.DyadicRank.MomentStreamScan

/-! The format has a witness of exactly the declared size for every
raw input. Constructing the witness is separate from reading it. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (narrow)
open Batch (bits lt_two_pow)
open MomentLink (address)
open MomentPacked (seed seed_spec view)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load)
variable {n A k : ℕ} {b : Bank}

theorem length_eq (N : Input n) (xs : List (Fin n)) :
    (stream N xs).length = xs.length+raw N xs := by
  induction xs with
  | nil => simp [stream,raw]
  | cons x xs ih =>
    simp only [stream,line,List.length_append,List.length_map,List.length_cons,ih,raw,
      List.map_cons,List.sum_cons]
    omega

theorem reads_of_fields (us : List (Option (Fin n)))
    (hb : k+us.length*bits n ≤ b.size) (ha : k+us.length*bits n < 2^A)
    (hv : ∀ i (hi : i < us.length), load (bits n) (k+i*bits n) b = address us[i]) :
    Reads A b k us := by
  induction us generalizing k with
  | nil => trivial
  | cons u us ih =>
    rw [List.length_cons,Nat.succ_mul] at hb ha
    have head := hv 0 (by simp)
    rw [Nat.zero_mul,Nat.add_zero] at head
    refine ⟨by omega,by omega,head,ih (by omega) (by omega) ?_⟩
    intro i hi
    have he := hv (i+1) (Nat.succ_lt_succ hi)
    rw [Nat.succ_mul,add_comm (i*bits n),← add_assoc] at he
    exact he

theorem exists_image (N : Input n) :
    ∃ b : Bank, b.size = size n (Arena.entries N) ∧ Encoded N b := by
  let us := stream N (List.finRange n)
  let f := fun i : Fin us.length => address us[i.val]
  let a : Bank := Array.replicate (size n (Arena.entries N)) (narrow 1 0)
  have hs : 0+us.length*bits n = size n (Arena.entries N) := by
    simp only [us,length_eq,List.length_finRange,raw_eq,size,zero_add]
  have he : a.size = size n (Arena.entries N) := by simp [a]
  obtain ⟨hw,hv,_⟩ := seed_spec f (hs.trans he.symm).le
  refine ⟨(seed 0 f a).1,hw.size.trans he,reads_of_fields us
    (hs.trans (hw.size.trans he).symm).le (hs.trans_lt (lt_two_pow _)) ?_⟩
  intro i hi
  exact congrFun hv ⟨i,hi⟩

end DyadicRank.MomentStream
