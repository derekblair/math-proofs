import MathProofs.DyadicRank.PanelBuild

/-! Keep the packed overlap counts through screening. Only the determinant
is reconstructed over the integers. The full panel in the reference
specification is used to identify the selected rows and divisor. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse Finset
variable {n p r : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}

structure Block (xs : List (Fin n)) where
  z : Selected xs.toFinset
  divisor : Word (spanBits n (keys z.ids).card + 1)
  counts : Words (bits (limit (Fin n)))

def retainCounts (h : Heap n) (p : ℕ) (xs : List (Fin n)) (a : Panel xs) : Block xs :=
  ⟨a.z,a.divisor,rectangleWords h p xs a.z⟩

def reference (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  retainCounts h p xs (chosenRun 0 h p xs).1

/-- Size in bits of the IDs, signed divisor and rectangular array.
The proof fields and accounting counters are outside the payload. -/
def payloadSize (a : Block xs) :=
  a.z.ids.size*height n + a.counts.size*bits (limit (Fin n)) +
    (spanBits n (keys a.z.ids).card+1)

def rowBits (n r : ℕ) := height n + r*bits (limit (Fin n))

theorem counts_size (h : Heap n) (p : ℕ) (xs : List (Fin n)) (z : Selected xs.toFinset) :
    (rectangleWords h p xs z).size = xs.toFinset.card * (keys z.ids).card := by
  have ha : (uniqueIds xs).1.toArray.size = xs.toFinset.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr (rowOrder xs)
  simp only [rectangleWords,encode,Array.size_map,rectangleCells,pack,Array.size_ofFn,
    ha,key_count z.ids z.nodup]

theorem payloadSize_le (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    payloadSize (reference h p xs) ≤ xs.toFinset.card * rowBits n r + (spanBits n r+1) := by
  let z := chosen h p xs
  have hs : (keys z.ids).card ≤ r := chosen_rank t hr
  have hi : z.ids.size ≤ xs.toFinset.card := by
    rw [← key_count z.ids z.nodup]
    simpa only [Fintype.card_coe] using card_le_univ (keys z.ids)
  change z.ids.size*height n + (rectangleWords h p xs z).size*bits (limit (Fin n)) +
    (spanBits n (keys z.ids).card+1) ≤ _
  rw [counts_size,rowBits,mul_add,← mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hi)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))) (Nat.succ_le_succ (span_mono n hs))

/-- One overlap pass, then a determinant on the selected rows of
that array. Reserve the entire persistent payload for writing. -/
def saveBlock (w : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Block xs × ℕ :=
  let z := chosen h p xs
  let s := keys z.ids
  let cells := rectangleCells h p xs z
  let counts := encode (bits (limit (Fin n))) cells
  let g := blockDivisor n s (decode (rowOrder xs) (winnerOrder z) counts)
  let a : Block xs := ⟨z,bias (spanBits n s.card) g.1,counts⟩
  (a,selectionUnits n w z + rectangleUnits n w cells + g.2 + payloadSize a)

theorem saveBlock_eq (w : ℕ) (t : Index h p (panel N xs ys).1) :
    (saveBlock w h p xs).1 = reference h p xs :=
  congrArg (fun u : Panel xs × ℕ => retainCounts h p xs u.1) (packedRun_eq 0 t)

theorem determinant_le (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    let z := chosen h p xs
    let M := decode (rowOrder xs) (winnerOrder z) (rectangleWords h p xs z)
    (blockDivisor n (keys z.ids) M).2 ≤
      xs.toFinset.card * Bits.divisorRate (Fin n) r + Bits.boardBudget (Fin n) 0 := by
  let z := chosen h p xs
  have ha : (keys z.ids).card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ (keys z.ids)
  dsimp only
  rw [rectangleWords_eq t,blockDivisor_eq]
  exact (Bits.boardDivisor_spec _ _).2.trans (Bits.divisor_amortized _ _ _ _ ha (chosen_rank t hr))

def rowRate (n w r : ℕ) :=
  2*arcRate n w r + (height n+1)*voteRate n r + Bits.divisorRate (Fin n) r + rowBits n r

theorem saveBlock_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) (hp : 1 ≤ r) :
    (saveBlock w h p xs).2 ≤ arcs N xs.toFinset ys.toFinset * arcRate n w r +
      xs.toFinset.card * rowRate n w r + fixedFee n r := by
  have hs : payloadSize (saveBlock w h p xs).1 ≤
      xs.toFinset.card * rowBits n r + (spanBits n r+1) := by
    rw [saveBlock_eq w t]
    exact payloadSize_le t hr
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (chosen_le w t hr hp)
    (rectangleUnits_le w t hr)) (determinant_le t hr)) hs).trans_eq ?_
  unfold rowRate arcRate fixedFee
  ring

end DyadicRank.Cache.Slots.Deferred
