import MathProofs.DyadicRank.DeferredLayout
import MathProofs.DyadicRank.PanelOpen

/-! Space for the retained payload and the fixed-width count directory.
Charge the logical transfers of a packing or readback pass separately. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse
variable {n d p r : ℕ} {vs xs ys : List (Fin n)} {h : Heap n} {N : Input n}

def payloadTotal : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → ℕ
  | 0, _, _ => 0
  | d+1, vs, f =>
    payloadTotal d (left vs) f.1 + payloadTotal d (right vs) f.2.1 +
      payloadSize f.2.2.1 + payloadSize f.2.2.2

def payloadLimit (n r d m : ℕ) :=
  d*m*rowBits n r + directoryFee d*(spanBits n r+1)

theorem blockSpace (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    (reference h p xs).counts.toList.length ≤ xs.length*r ∧
    payloadSize (reference h p xs) ≤ xs.length*rowBits n r + (spanBits n r+1) := by
  constructor
  · have he : (reference h p xs).counts.toList.length =
        (rectangleWords h p xs (chosen h p xs)).size := by
      change (rectangleWords h p xs (chosen h p xs)).toList.length = _
      simp
    rw [he,counts_size]
    exact Nat.mul_le_mul xs.toFinset_card_le (chosen_rank t hr)
  · exact (payloadSize_le t hr).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ xs.toFinset_card_le) _)

theorem space (t : Represents h d p (route N d vs).1) (hr : bounded (host N) r d vs) :
    let f := snapshot h d vs p
    (flatten d vs f).length ≤ d*vs.length*r ∧
      payloadTotal d vs f ≤ payloadLimit n r d vs.length := by
  induction d generalizing vs p with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    obtain ⟨al,bl⟩ := ih t.2.1 hl
    obtain ⟨au,bu⟩ := ih t.2.2.1 hu
    obtain ⟨ax,bx⟩ := blockSpace t.2.2.2.1 hx
    obtain ⟨ay,byFee⟩ := blockSpace t.2.2.2.2 hy
    have he : vs.length = (left vs).length + (right vs).length := by
      rw [← List.length_append,join]
    simp only [snapshot,flatten,payloadTotal,List.length_append]
    constructor
    · refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add al au) ax) ay).trans_eq ?_
      rw [he]
      ring
    · refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bl bu) bx) byFee).trans_eq ?_
      unfold payloadLimit
      rw [he,directoryFee]
      ring

def packedSize (d : ℕ) (vs : List (Fin n)) (a : PackedCounts d vs) :=
  payloadTotal d vs (readCounts a) + directoryFee d * (2*cursorWidth a.data.size)

def spaceLimit (n r d : ℕ) :=
  payloadLimit n r d n + directoryFee d * (2*cursorWidth (d*n*r))

theorem dataSize (d : ℕ) (vs : List (Fin n)) (f : Archive d vs) :
    (writeCounts d vs f).data.size = (flatten d vs f).length := by
  simp [writeCounts]

theorem retained_le (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) :
    let a := Arena.compile o N
    let f := (save (word n (Arena.entries N)) o (restore n a)).1
    let d := depth o
    sizeBits a + packedSize d o.vertices (writeCounts d o.vertices f) ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + spaceLimit n r d := by
  obtain ⟨he,_⟩ := save_spec o N hr hp
  obtain ⟨hs,ht⟩ := space (compiled o N).1.tree hr
  rw [length_eq] at hs ht
  dsimp only
  rw [he,packedSize,readCounts_writeCounts,dataSize]
  exact Nat.add_le_add (compiled o N).2 (Nat.add_le_add ht
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (Nat.succ_le_succ hs)))))

/-- One logical copy of the count words and one transfer of each
offset and length. Reserve two cursor-width operations per word and
one final test per rectangle. -/
def passFee (n α d t : ℕ) :=
  let L := cursorWidth t
  let k := bits (limit (Fin n))
  t*(transfer α k + transfer L k + 2*L) + directoryFee d*(2*transfer α L + L)

theorem passFee_mono (n α d : ℕ) : Monotone (passFee n α d) := by
  intro i j hij
  have hl : cursorWidth i ≤ cursorWidth j := Nat.clog_mono_right 2 (Nat.succ_le_succ hij)
  have ht : transfer (cursorWidth i) (bits (limit (Fin n))) ≤
      transfer (cursorWidth j) (bits (limit (Fin n))) :=
    Nat.succ_le_succ (Nat.add_le_add_left hl (bits (limit (Fin n))))
  have ha : transfer α (cursorWidth i) ≤ transfer α (cursorWidth j) :=
    Nat.succ_le_succ (Nat.add_le_add_right hl _)
  exact Nat.add_le_add
    (Nat.mul_le_mul hij (Nat.add_le_add (Nat.add_le_add_left ht _) (Nat.mul_le_mul_left 2 hl)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 ha) hl))

end DyadicRank.Cache.Slots.Deferred
