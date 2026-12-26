import MathProofs.DyadicRank.WordSum
import MathProofs.DyadicRank.SieveBudget

/-! Combination costs for an entire signed recurrence in one field.
The second component of each leaf travels through the same recursion as its value.
All merged weights and intermediate scalar answers stay in the same residue representation. -/
noncomputable section
namespace DyadicRank.WordSieve
open Bits Sieve Finset
variable {V : Type} [Fintype V] {q : ℕ} [Fact q.Prime]

/-- One call per branch. Subtraction applies only to the answer. -/
def runWith (b q : ℕ) :
    (p : ℕ) → (Fin p → Row V) → (List (Row V) → ℕ × ℕ) → ℕ × ℕ
  | 0, _, g => g []
  | p+1, w, g =>
    let free := runWith b q p (fun i => w i.succ) (fun zs => g (w 0 :: zs))
    let parts := fun i : Fin p =>
      let m := combine b q w i
      let z := runWith b q p m.1 g
      (z.1,m.2+z.2)
    let joined := collect b q (univ.toList.map parts)
    let t := subtract b q free.1 joined.1
    (t.1,free.2+joined.2+t.2)

/-- The original interface for callers pricing the leaves separately. -/
def run (b q p : ℕ) (w : Fin p → Row V) (g : List (Row V) → ℕ) :=
  runWith b q p w (fun zs => (g zs,0))

def price (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 =>
    price b n p + p*(p*(n*productCost b)+price b n p+addCost b) + (productCost b+addCost b)

/-- The exact counter adds all leaf charges with multiplicity, including
those at branches whose values cancel in the field. -/
theorem runWith_spec (b : ℕ) (hq : q ≤ 2^b) (p : ℕ) (w : Fin p → Weight V)
    (f : List (Weight V) → ℤ) (e : List (Weight V) → ℕ) (g : List (Row V) → ℕ × ℕ)
    (hf : ∀ zs, g (zs.map (reprRow q)) = ((f zs : ZMod q).val,e zs)) :
    runWith b q p (fun i => reprRow q (w i)) g =
      (((visit (· - ·) p w f : ℤ) : ZMod q).val,
        price b (Fintype.card V) p + visit (· + ·) p w e) := by
  induction p generalizing f e g with
  | zero => simpa only [runWith,price,visit,Nat.zero_add,List.map_nil] using hf []
  | succ p ih =>
    let u := fun i => reprRow q (w i)
    let t := price b (Fintype.card V) p
    let c := p*(Fintype.card V*productCost b)
    let v := fun i : Fin p => ((visit (· - ·) p (Sieve.merge w i) f : ℤ) : ZMod q)
    let a := fun i : Fin p => visit (· + ·) p (Sieve.merge w i) e
    let parts := fun i : Fin p =>
      let m := combine b q u i
      let z := runWith b q p m.1 g
      (z.1,m.2+z.2)
    have he (i : Fin p) : parts i = ((v i).val,c+t+a i) := by
      simp only [parts,u,combine_spec b hq,ih _ f e g hf,v,c,t,a,Nat.add_assoc]
    have hj := collect_extra b hq v (c+t) a parts he univ.toList
    rw [sum_map_toList,sum_map_toList,length_toList,card_univ,Fintype.card_fin] at hj
    have ha := ih (fun i => w i.succ) (fun zs => f (w 0 :: zs)) (fun zs => e (w 0 :: zs))
      (fun ys => g (u 0 :: ys)) (fun zs => hf (w 0 :: zs))
    simp only [runWith,visit,Int.cast_sub,Int.cast_sum]
    simp only [u,parts] at hj ha
    simp only [ha,hj,subtract_spec b hq,price,v,c,t,a]
    congr 1
    omega

theorem run_spec (b : ℕ) (hq : q ≤ 2^b) (p : ℕ) (w : Fin p → Weight V)
    (f : List (Weight V) → ℤ) (g : List (Row V) → ℕ)
    (hf : ∀ zs, g (zs.map (reprRow q)) = (f zs : ZMod q).val) :
    run b q p (fun i => reprRow q (w i)) g =
      (((visit (· - ·) p w f : ℤ) : ZMod q).val,price b (Fintype.card V) p) := by
  have hz : visit (· + ·) p w (fun _ => (0:ℕ)) = 0 := by
    induction p with
    | zero => rfl
    | succ p ih => simp [visit,ih]
  unfold run
  rw [runWith_spec b hq p w f (fun _ => 0) (fun zs => (g zs,0))
    (fun zs => Prod.ext (hf zs) rfl),hz,Nat.add_zero]

/-- Length-sensitive envelope. A free branch adds one surviving role.
Each of the p merged branches leaves the terminal length unchanged. -/
def leafSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, F => F 0
  | p+1, F => leafSum p (fun j => F (j+1)) + p * leafSum p F

omit [Fintype V] in
theorem visit_le_leafSum (p : ℕ) (w : Fin p → Weight V) (e : List (Weight V) → ℕ)
    (F : ℕ → ℕ) (h : ∀ zs, e zs ≤ F zs.length) :
    visit (· + ·) p w e ≤ leafSum p F := by
  induction p generalizing e F with
  | zero => exact h []
  | succ p ih =>
    rw [visit,leafSum]
    refine Nat.add_le_add (ih _ (fun zs => e (w 0 :: zs)) (fun j => F (j+1))
      (fun zs => h (w 0 :: zs))) ?_
    calc
      _ ≤ ∑ _i : Fin p, leafSum p F := sum_le_sum fun i _ => ih (Sieve.merge w i) e F h
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem leafSum_le (p : ℕ) (F : ℕ → ℕ) (c : ℕ) (h : ∀ j ≤ p, F j ≤ c) :
    leafSum p F ≤ p.factorial * c := by
  induction p generalizing F with
  | zero => simpa [leafSum] using h 0 le_rfl
  | succ p ih =>
    rw [leafSum,Nat.factorial_succ]
    exact (Nat.add_le_add (ih (fun j => F (j+1)) (fun j hj => h _ (Nat.succ_le_succ hj)))
      (Nat.mul_le_mul_left p (ih F (fun j hj => h j (by omega))))).trans_eq (by ring)

/-- The pointwise merge reads the tail row and writes the result.
Only the designated row also reads the leading weight. -/
def mergeTransfers (n : ℕ) {p : ℕ} (i : Fin p) :=
  ∑ j : Fin p, n * (2 + if i = j then 1 else 0)

theorem mergeTransfers_eq (n : ℕ) {p : ℕ} (i : Fin p) :
    mergeTransfers n i = n*(p*2+1) := by
  rw [mergeTransfers,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul]
  simp

/-- Logical transfers at the combining nodes of runWith. Each accumulation
and final subtraction reads two answers and writes one. -/
def sieveTransfers (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 =>
    let t := sieveTransfers n p
    t + (∑ i : Fin p, (mergeTransfers n i + t + 3)) + 3

theorem sieveTransfers_le (n p : ℕ) :
    sieveTransfers n p ≤ 3 * overheadCost n p := by
  induction p with
  | zero => simp [sieveTransfers,overheadCost]
  | succ p ih =>
    have he : p ≤ p*p := by
      rcases Nat.eq_zero_or_pos p with h|h
      · simp [h]
      · exact Nat.le_mul_of_pos_right _ h
    simp only [sieveTransfers,mergeTransfers_eq,sum_const,card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,overheadCost]
    nlinarith [Nat.mul_le_mul_right n he,Nat.mul_le_mul_left (p+1) ih]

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
