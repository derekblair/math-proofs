import MathProofs.DyadicRank.WordSum
import MathProofs.DyadicRank.SieveBudget

/-! Combination costs for an entire signed recurrence in one field.
The leaf kernel costs are separate. All merged weights and all
intermediate scalar answers stay in the same residue representation. -/
noncomputable section
namespace DyadicRank.WordSieve
open Bits Sieve Finset
variable {V : Type} [Fintype V] {q : ℕ} [Fact q.Prime]

def run (b q : ℕ) :
    (p : ℕ) → (Fin p → Row V) → (List (Row V) → ℕ) → ℕ × ℕ
  | 0, _, g => (g [],0)
  | p+1, w, g =>
    let free := run b q p (fun i => w i.succ) (fun zs => g (w 0 :: zs))
    let parts := fun i : Fin p =>
      let m := combine b q w i
      let z := run b q p m.1 g
      (z.1,m.2+z.2)
    let joined := collect b q (univ.toList.map parts)
    let t := subtract b q free.1 joined.1
    (t.1,free.2+joined.2+t.2)

def price (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 =>
    price b n p + p*(p*(n*productCost b)+price b n p+addCost b) + (productCost b+addCost b)

theorem run_spec (b : ℕ) (hq : q ≤ 2^b) (p : ℕ) (w : Fin p → Weight V)
    (f : List (Weight V) → ℤ) (g : List (Row V) → ℕ)
    (hf : ∀ zs, g (zs.map (reprRow q)) = (f zs : ZMod q).val) :
    run b q p (fun i => reprRow q (w i)) g =
      (((visit (· - ·) p w f : ℤ) : ZMod q).val,price b (Fintype.card V) p) := by
  induction p generalizing f g with
  | zero => exact Prod.ext (hf []) rfl
  | succ p ih =>
    let u := fun i => reprRow q (w i)
    let t := price b (Fintype.card V) p
    let c := p*(Fintype.card V*productCost b)
    let v := fun i : Fin p => ((visit (· - ·) p (Sieve.merge w i) f : ℤ) : ZMod q)
    let parts := fun i : Fin p =>
      let m := combine b q u i
      let z := run b q p m.1 g
      (z.1,m.2+z.2)
    have he (i : Fin p) : parts i = ((v i).val,c+t) := by
      simp only [parts,u,combine_spec b hq,ih _ f g hf,v,c,t]
    have hj := collect_spec b hq v (c+t) parts he univ.toList
    rw [sum_map_toList,length_toList,card_univ,Fintype.card_fin] at hj
    have ha := ih (fun i => w i.succ) (fun zs => f (w 0 :: zs))
      (fun ys => g (u 0 :: ys)) (fun zs => hf (w 0 :: zs))
    rw [run,visit,Int.cast_sub,Int.cast_sum]
    simp only [u,parts] at hj ha
    simp only [ha,hj,subtract_spec b hq,price]
    rfl

theorem price_le (b n p : ℕ) :
    price b n p ≤ overheadCost n p * (productCost b+addCost b) := by
  induction p with
  | zero => simp [price,overheadCost]
  | succ p ih =>
    rw [price,overheadCost]
    have ht := Nat.mul_le_mul_left (p+1) ih
    have hs : 0 ≤ p*p*n*addCost b + p*productCost b := Nat.zero_le _
    linarith

theorem price_bound (b n p : ℕ) :
    price b n p ≤ p.factorial*p*(p*p*n+p+1)*(productCost b+addCost b) :=
  (price_le _ _ _).trans (Nat.mul_le_mul_right _ (overhead_le _ _))

end DyadicRank.WordSieve
