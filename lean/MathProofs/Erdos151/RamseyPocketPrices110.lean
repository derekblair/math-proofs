import MathProofs.Erdos151.RamseyColor102

/-! Charge each maximal row the weight of the independent k-sets it misses.
A disjoint family of signatures uses each weight at most once. This version
of the price argument needs only the maximal rows, with no size budget on
the extension. It proves the original spoke check. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.PocketPrices110

/-- A price list consists of pairs (mask, weight). -/
def price (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,w) :: ps => (if a &&& x = 0 then w else 0) + price x ps

def check (k d b : ℕ) (ts ps : List (ℕ × ℕ)) : Bool :=
  decide ((ps.map Prod.snd).sum < d*b) &&
    ps.all (fun p => decide ((p.1,k) ∈ ts)) &&
    ts.all (fun t => decide (b ≤ price t.1 ps))

variable {k d b : ℕ} {ts ps : List (ℕ × ℕ)}

/-- A common missed mask forces a common bit, even for equal rows. -/
private theorem overlap {a x y : ℕ} (m : (a,k) ∈ ts)
    (hx : a &&& x = 0) (hy : a &&& y = 0) :
    signatureAt k x ts &&& signatureAt k y ts ≠ 0 := by
  have hit : ∃ i, (signatureAt k x ts).testBit i = true ∧
      (signatureAt k y ts).testBit i = true := by
    induction ts with
    | nil => exact (List.not_mem_nil m).elim
    | cons z ts ih =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨0,by simp [signatureAt,hx],by simp [signatureAt,hy]⟩
      obtain ⟨i,p,q⟩ := ih m
      exact ⟨i+1,by simp [signatureAt,Nat.testBit_or,Nat.testBit_shiftLeft,p],
        by simp [signatureAt,Nat.testBit_or,Nat.testBit_shiftLeft,q]⟩
  obtain ⟨i,p,q⟩ := hit
  intro e
  have eq := congrArg (fun n : ℕ => n.testBit i) e
  simp [Nat.testBit_and,p,q] at eq

private theorem free {x : ℕ} (valid : ∀ p ∈ ps, (p.1,k) ∈ ts)
    (zero : signatureAt k x ts = 0) : price x ps = 0 := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    obtain ⟨a,w⟩ := z
    have m : (a,k) ∈ ts := valid _ (List.mem_cons_self ..)
    have hit : a &&& x ≠ 0 := fun miss => overlap m miss miss (by rw [Nat.and_self,zero])
    rw [price,ite_eq_right hit,ih (fun p u => valid p (List.mem_cons_of_mem _ u)),zero_add]

theorem upper (valid : ∀ p ∈ ps, (p.1,k) ∈ ts) (D : Finset ℕ) (f : ℕ → ℕ)
    (encode : ∀ v ∈ D, signatureAt k (f v) ts = v)
    (apart : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) :
    (∑ v ∈ D, price (f v) ps) ≤ (ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp [price]
  | cons z ps ih =>
    obtain ⟨a,w⟩ := z
    have m : (a,k) ∈ ts := valid _ (List.mem_cons_self ..)
    have once : (D.filter fun v => a &&& f v = 0).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro v u i j
      obtain ⟨iv,hv⟩ := mem_filter.mp i
      obtain ⟨iu,hu⟩ := mem_filter.mp j
      by_contra ne
      exact overlap m hv hu (by rw [encode v iv,encode u iu,apart v iv u iu ne])
    simp only [List.map_cons,List.sum_cons,price,sum_add_distrib,← sum_filter,sum_const,
      smul_eq_mul]
    exact Nat.add_le_add (by simpa only [one_mul] using Nat.mul_le_mul_right w once)
      (ih (fun p u => valid p (List.mem_cons_of_mem _ u)))

theorem spoke {g : List ℕ} (ok : check k d b (rows g) ps = true) :
    spokeCheck k d g = true := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨gap,mem⟩,cost⟩ := ok
  have valid : ∀ p ∈ ps, (p.1,k) ∈ rows g :=
    fun p i => of_decide_eq_true (List.all_eq_true.mp mem p i)
  have one (v) (i : v ∈ spokeSignatures k g) :
      ∃ x, b ≤ price x ps ∧ signatureAt k x (rows g) = v := by
    obtain ⟨t,j,rfl⟩ := List.mem_map.mp i
    exact ⟨t.1,of_decide_eq_true (List.all_eq_true.mp cost t j),rfl⟩
  have nz : (spokeSignatures k g).all (fun v => v != 0) = true := by
    apply List.all_eq_true.mpr
    intro v i
    obtain ⟨x,hx,e⟩ := one v i
    have ne : v ≠ 0 := by
      intro eq
      rw [free valid (e.trans eq)] at hx
      have := Nat.eq_zero_of_le_zero hx
      rw [this,mul_zero] at gap
      exact Nat.not_lt_zero _ gap
    simpa using ne
  have noPack : ∀ D : Finset ℕ, (∀ v ∈ D, v ∈ spokeSignatures k g) → D.card = d →
      (∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) → False := by
    intro D incl size apart
    have each (v) (i : v ∈ D) := one v (incl v i)
    choose! f lower encode using each
    have pay := sum_le_sum lower
    rw [sum_const,smul_eq_mul,size] at pay
    exact (not_le_of_gt gap) (pay.trans (upper valid D f encode apart))
  simp only [spokeCheck,nz,Color102.excludes_of_noPack d _ nz noPack,Bool.and_true]

end Erdos151.ActiveCuts.RowMasks.PocketPrices110
