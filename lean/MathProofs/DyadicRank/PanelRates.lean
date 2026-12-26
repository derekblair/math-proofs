import MathProofs.DyadicRank.PanelBound
import MathProofs.DyadicRank.PanelBlock

/-! Rank-sensitive rates for the two reconstructions. The projection's
square work is amortized using the length of its list, not a worst-case
square at every vertex. The empty determinant has its own allowance. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse

theorem wordWidth_mono (W : ℕ) : Monotone (fun d => wordWidth d W) := by
  intro d r h
  have hl : logs d W ≤ logs r W :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.clog_mono_right 2 h) _) _
  exact Nat.clog_mono_right 2 (searchLimit_mono (Nat.mul_le_mul (Nat.succ_le_succ h) hl))

def squareFeed (d b k : ℕ) :=
  d*d*(4*(b+1)*k) + (b+22*d^3*perCube b k)

def rowFeed (d b k : ℕ) :=
  d*(4*(b+1)*k) + d*(d*macCost b)

def entryFee (b k l α : ℕ) :=
  2*((23*l*l+25*l+1)*perCube b k) + (α+1)*(3*l+1)

def uniformRate (J : Type) [Fintype J] (r α : ℕ) :=
  let L := limit J
  let b := wordWidth (r+1) L
  let k := Nat.clog 2 (L+1)
  let H := logs (r+1) L
  let t := 2*r*H
  2*H*squareFeed r b k + t*rowFeed r b k + r*entryFee b k t α

/-- The same list pays for square work once per prime and for a
rectangular product and laid recovery in each row. -/
theorem uniformBudget_le (J : Type) [Fintype J] (a d r α : ℕ) (ha : d ≤ a) (hr : d ≤ r) :
    uniformBudget a d (wordWidth (d+1) (limit J)) (Nat.clog 2 (limit J+1))
      (moduli 1 (radius J d)).length α ≤ a * uniformRate J r α := by
  let L := limit J
  let b := wordWidth (d+1) L
  let w := wordWidth (r+1) L
  let k := Nat.clog 2 (L+1)
  let H := logs (r+1) L
  let l := (moduli 1 (radius J d)).length
  let t := 2*r*H
  have hw : b ≤ w := wordWidth_mono L (Nat.succ_le_succ hr)
  have hl : l ≤ 2*d*H := reconstruction_count_nat J r d hr
  have ht : l ≤ t := hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
  have hx : l ≤ 2*a*H := hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
  have hs : squareFeed d b k ≤ squareFeed r w k := by
    unfold squareFeed perCube cellCost productCost
    gcongr
  have hf : rowFeed d b k ≤ rowFeed r w k := by
    unfold rowFeed macCost productCost
    gcongr
  have he : entryFee b k l α ≤ entryFee w k t α := by
    unfold entryFee perCube cellCost productCost
    gcongr
  change l * (squareFeed d b k + a*rowFeed d b k) + a*d*entryFee b k l α ≤
    a*(2*H*squareFeed r w k + t*rowFeed r w k + r*entryFee w k t α)
  rw [mul_add l]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx hs)
    (Nat.mul_le_mul ht (Nat.mul_le_mul_left a hf)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left a hr) he)).trans_eq (by ring)

theorem oddSearch_mono : Monotone oddSearchRate := by
  intro i j h
  have ha : oddFactor i ≤ oddFactor j :=
    Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)))
  have hn : PrimeTable.limitFor 2 i ≤ PrimeTable.limitFor 2 j :=
    searchLimit_mono (Nat.add_le_add_right h _)
  have hb := Nat.clog_mono_right 2 hn
  have hw : PrimeTable.width (PrimeTable.limitFor 2 i) ≤
      PrimeTable.width (PrimeTable.limitFor 2 j) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn)))
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) (Nat.mul_le_mul (Nat.add_le_add_right hb 2) ha))
    (Nat.mul_le_mul (Nat.succ_le_succ ha) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hb)))

theorem boardRate_mono (J : Type) [Fintype J] : Monotone (boardRate J) := by
  intro d r h
  have hp : limit J ^ d ≤ limit J ^ r := Nat.pow_le_pow_right (le_max_left _ _) h
  have hl : Radix.requests (limit J ^ d) ≤ Radix.requests (limit J ^ r) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hp))
  have hb : panelWidth (limit J ^ d) ≤ panelWidth (limit J ^ r) :=
    Nat.clog_mono_right 2 (searchLimit_mono (Nat.add_le_add_right hl _))
  have hm := Nat.clog_mono_right 2 h
  dsimp only [boardRate]
  refine Nat.add_le_add ?_ (oddSearch_mono hl)
  dsimp only [PanelDet.trialRate, Rank48.setupCost, SevenWords.price, perCube, cellCost, productCost]
  gcongr

def divisorRate (J : Type) [Fintype J] (r : ℕ) :=
  (Nat.clog 2 (limit J)+4)*boardRate J r*48^(Nat.clog 2 r / 2)

theorem divisor_amortized (J : Type) [Fintype J] (a d r : ℕ) (ha : d ≤ a) (hr : d ≤ r) :
    boardBudget J d ≤ a * divisorRate J r + boardBudget J 0 := by
  rcases Nat.eq_zero_or_pos d with h|h
  · subst d
    exact Nat.le_add_left _ _
  have hl : Nat.clog 2 (limit J)*d+4 ≤ a*(Nat.clog 2 (limit J)+4) := by
    nlinarith [Nat.mul_le_mul_left (Nat.clog 2 (limit J)) ha]
  have ht : 48^(Nat.clog 2 d / 2) ≤ (48:ℕ)^(Nat.clog 2 r / 2) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.clog_mono_right 2 hr))
  refine (boardBudget_le J d).trans (le_trans ?_ (Nat.le_add_right _ _))
  unfold divisorRate
  exact (Nat.mul_le_mul (Nat.mul_le_mul hl (boardRate_mono J hr)) ht).trans_eq (by ring)

end DyadicRank.Bits

namespace DyadicRank.Cache.Slots
open Arena Route Sparse Finset
variable {n p r : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}

theorem chosen_rank (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    (keys (chosen h p xs).ids).card ≤ r := by
  have hb := panelTree_basis t (depth (listing xs.toFinset)) (listing xs.toFinset).vertices
  have he := hb.size
  rw [rows_eq] at he
  exact he.le.trans ((Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_submatrix_le _ _ _).trans hr))

theorem packedRun_le (α : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    (packedRun α h p xs).2 ≤ xs.toFinset.card *
      (Bits.uniformRate (Fin n) r α + Bits.divisorRate (Fin n) r) + Bits.boardBudget (Fin n) 0 := by
  let d := (keys (chosen h p xs).ids).card
  have ha : d ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ (keys (chosen h p xs).ids)
  have hd := chosen_rank t hr
  rw [packedRun_eq α t]
  refine (chosenRun_spec α t).2.trans ?_
  rw [mul_add,add_assoc]
  exact Nat.add_le_add (Bits.uniformBudget_le _ _ _ _ _ ha hd)
    (Bits.divisor_amortized _ _ _ _ ha hd)

end DyadicRank.Cache.Slots
