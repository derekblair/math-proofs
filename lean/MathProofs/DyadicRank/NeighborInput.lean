import MathProofs.DyadicRank.NeighborStamp

/-! Buffer a single raw list by a forward pass, then send its
elements to the stamp table in descending address order. The raw
width is independent of the width for the distinct neighbors. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec)
open Packed (headWidth)
open Route (Input)
variable {n R : ℕ}

structure Raw (n R : ℕ) where
  data : Array (Fin n)
  pos : Word R

def copy (a : Raw n R) (y : Fin n) : Raw n R :=
  ⟨a.data.push y,(advance R a.pos.val 1).1⟩

theorem copy_spec (ys : List (Fin n)) (a : Raw n R) (h : a.pos.val+ys.length < 2^R) :
    let z := ys.foldl copy a
    z.data.toList = a.data.toList ++ ys ∧ z.pos.val = a.pos.val+ys.length := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.length_cons] at h
    have he : (copy a y).pos.val = a.pos.val+1 :=
      (advance_spec (L := R) (x := a.pos.val) (y := 1) (by omega)).2
    obtain ⟨hd,hp⟩ := ih (copy a y) (by rw [he]; omega)
    rw [List.foldl_cons]
    refine ⟨hd.trans ?_,hp.trans ?_⟩
    · simp [copy]
    · rw [he,List.length_cons]; omega

def spool (R : ℕ) (ys : List (Fin n)) :=
  ys.foldl copy (Raw.mk #[] (narrow R 0))

theorem spool_spec (ys : List (Fin n)) (h : ys.length < 2^R) :
    let t := spool R ys
    t.data.toList = ys ∧ t.pos.val = ys.length ∧ t.data.size = ys.length := by
  have hz := narrow_ok R 0 (by positivity)
  obtain ⟨hd,hp⟩ := copy_spec ys (Raw.mk #[] (narrow R 0)) (by simpa only [hz,zero_add] using h)
  have he : (spool R ys).data.toList = ys := by simpa [spool] using hd
  refine ⟨he,?_,by simpa using congrArg List.length he⟩
  simpa only [spool,hz,zero_add] using hp

def ingest (R : ℕ) (x : Fin n) (ys : List (Fin n)) (a : Buffer n) :=
  let t := spool R ys
  (descend t.data (takeKey x) t.pos a,t.pos.val)

theorem ingest_spec (x : Fin n) (ys : List (Fin n)) (a : Buffer n)
    (hr : ys.length < 2^R) (ha : a.marks.size = n) (hf : Fresh a.marks x)
    (hp : a.pos.val+(keep ys).length < 2^headWidth n) :
    Written x ys a (ingest R x ys a).1 ∧ (ingest R x ys a).2 = ys.length := by
  obtain ⟨hd,he,_⟩ := spool_spec ys hr
  simp only [ingest]
  rw [read_zero _ _ _ _ ys hd he]
  exact ⟨take_spec x ys a ha hf hp,he⟩

def FitsInput (N : Input n) (R : ℕ) : Prop := ∀ x, (N x).length < 2^R

theorem raw_le (N : Input n) (x : Fin n) : (N x).length ≤ rawCount N := by
  unfold rawCount
  exact Finset.single_le_sum (f := fun i => (N i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

theorem fits_total (N : Input n) : FitsInput N (Cache.Slots.Deferred.cursorWidth (rawCount N)) :=
  fun x => (raw_le N x).trans_lt (Packed.vertex_fit _)

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
