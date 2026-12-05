import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset
namespace PowerfulBatch

theorem rough_count (n B X : ℕ) (hn : n≠0) (bounds : n≤X ∧ X<(B+1)^5)
    (rough : ∀ p∈n.primeFactors,B<p) :
    (∑ p∈n.primeFactors,n.factorization p) ≤ 4 := by
  have L : (∏ p∈n.primeFactors,(B+1)^(n.factorization p)) ≤
          (∏ p∈n.primeFactors,p^(n.factorization p)) := by
    apply Finset.prod_le_prod
    · intro p _
      exact Nat.zero_le _
    · intro p hp
      exact Nat.pow_le_pow_left (rough p hp) _
  rw [Finset.prod_pow_eq_pow_sum] at L
  have N : (∏ p∈n.primeFactors,p^(n.factorization p))=n := Nat.factorization_prod_pow_eq_self hn
  rw [N] at L
  by_contra e
  have e' : 5≤∑ p∈n.primeFactors,n.factorization p := by omega
  have H := Nat.pow_le_pow_right (show 0<B+1 by omega) e'
  omega

theorem sparse_weighted_product (S : Finset ℕ) (E : ℕ → ℕ)
    (full : ∀ p∈S,2≤E p) (short : (∑ p∈S,E p)≤4) :
    (∃ a : ℕ, (∏ p∈S,p^(E p))=a^2) ∨ (∃ a : ℕ, (∏ p∈S,p^(E p))=a^3) := by
  by_cases allEven : ∀ p∈S, Even (E p)
  · left
    refine ⟨∏ p∈S,p^(E p/2),?_⟩
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul]
    obtain ⟨q,hq⟩ := allEven p hp
    have z : E p=E p/2*2 := by omega
    rw [←z]
  · push_neg at allEven
    obtain ⟨p,hp,hp'⟩ := allEven
    have hE : E p≤4 :=
      (Finset.single_le_sum (fun q hq => Nat.zero_le (E q)) hp).trans short
    have fixed : E p=3 := by
      have gl := full p hp
      by_contra h
      have a : E p=2 ∨ E p=4 := by omega
      rcases a with a|a
      · exact hp' (a ▸ (by decide : Even (2:ℕ)))
      · exact hp' (a ▸ (by decide : Even (4:ℕ)))
    have eqS : S={p} := by
      apply Finset.Subset.antisymm
      · intro q hq
        by_contra nh
        have ne : q≠p := by simpa using nh
        have l : E q ≤ ∑ i∈S.erase p,E i :=
          Finset.single_le_sum (fun q _ => Nat.zero_le (E q)) (Finset.mem_erase.mpr ⟨ne,hq⟩)
        have s := Finset.sum_erase_add (s:=S) E hp
        have gl := full q hq
        omega
      · exact Finset.singleton_subset_iff.mpr hp
    right
    exact ⟨p, by rw [eqS,Finset.prod_singleton,fixed]⟩

theorem rough_square_or_cube (n B X : ℕ) (hn : n≠0)
    (bounds : n≤X ∧ X<(B+1)^5)
    (rough : ∀ p∈n.primeFactors,B<p)
    (full : ∀ p∈n.primeFactors,2≤n.factorization p) :
    (∃ a : ℕ,n=a^2) ∨ (∃ a : ℕ,n=a^3) := by
  have v := sparse_weighted_product n.primeFactors n.factorization full (rough_count n B X hn bounds rough)
  have N : (∏ p∈n.primeFactors,p^(n.factorization p))=n := Nat.factorization_prod_pow_eq_self hn
  rwa [N] at v

#print axioms rough_count
#print axioms rough_square_or_cube

theorem small_prime_radical (n g B : ℕ) (hn : n≠0) (hg : g≠0)
    (rad : ∀ p, g.factorization p =
      if p≤B ∧ 0<n.factorization p then 1 else 0) :
    g^2∣n ↔ ∀ p, p≤B → 0<n.factorization p → 2≤n.factorization p := by
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ hg) hn,
      Nat.factorization_pow, Finsupp.le_def]
  constructor
  · intro H p hp Hpos
    simpa [Finsupp.smul_apply, nsmul_eq_mul, rad p, hp, Hpos] using H p
  · intro H p
    simp only [Finsupp.smul_apply,nsmul_eq_mul,rad p]
    by_cases hx : p≤B ∧ 0<n.factorization p
    · simpa [hx] using H p hx.1 hx.2
    · simp [hx]

theorem strip_small_prime_radical (n g B K : ℕ) (hn : n≠0) (hg : g≠0)
    (rad : ∀ p, g.factorization p =
      if p≤B ∧ 0<n.factorization p then 1 else 0)
    (lim : ∀ p, n.factorization p≤K) (p : ℕ) :
    (n / n.gcd (g^K)).factorization p =
      if p≤B then 0 else n.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hn (pow_ne_zero _ hg), Nat.factorization_pow]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.smul_apply, nsmul_eq_mul, rad p]
  by_cases hp : p≤B
  · by_cases hpos : 0<n.factorization p
    · simp [hp,hpos, min_eq_left (lim p)]
    · have h : n.factorization p=0 := by omega
      simp [hp,h]
  · simp [hp]

#print axioms small_prime_radical
#print axioms strip_small_prime_radical

def powerful (n : ℕ) : Prop :=
  ∀ p∈n.primeFactors,2≤n.factorization p

theorem mem_primes_pos (n p : ℕ) : p∈n.primeFactors ↔ 0<n.factorization p := by
  rw [←Nat.support_factorization, Finsupp.mem_support_iff]
  omega

theorem leaf_val_power (a d p : ℕ) :
    (a^d).factorization p = d*a.factorization p := by
  simp [Nat.factorization_pow,nsmul_eq_mul]

theorem square_powerful (a : ℕ) : powerful (a^2) := by
  intro p hp
  rw [mem_primes_pos, leaf_val_power] at hp
  rw [leaf_val_power]
  omega

theorem cube_powerful (a : ℕ) : powerful (a^3) := by
  intro p hp
  rw [mem_primes_pos, leaf_val_power] at hp
  rw [leaf_val_power]
  omega

def primeProduct (B : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (B+1)).filter Nat.Prime, p

theorem product_ne_zero (B : ℕ) : primeProduct B≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (Finset.mem_filter.mp hp).2.ne_zero

theorem product_valuation (B q : ℕ) : (primeProduct B).factorization q =
    if q≤B ∧ q.Prime then 1 else 0 := by
  let P := (Finset.range (B+1)).filter Nat.Prime
  have M (p : ℕ) : p∈P ↔ p≤B ∧ p.Prime := by simp [P,Nat.lt_succ_iff]
  have NE : ∀ p∈P, p≠0 := fun p hp => ((M p).mp hp).2.ne_zero
  change (∏ p∈P,p).factorization q = _
  rw [Nat.factorization_prod_apply NE]
  by_cases H : q∈P
  · rw [if_pos ((M q).mp H), Finset.sum_eq_single_of_mem q H]
    · exact (((M q).mp H).2).factorization_self
    · intro p hp hq
      simp [((M p).mp hp).2.factorization,Ne.symm hq]
  · rw [if_neg (fun Q => H ((M q).mpr Q))]
    apply Finset.sum_eq_zero
    intro p hp
    have hq : q≠p := fun e => H (e ▸ hp)
    simp [((M p).mp hp).2.factorization,hq]

theorem gcd_radical (n B : ℕ) (hn : n≠0) (p : ℕ) :
    (n.gcd (primeProduct B)).factorization p =
      if p≤B ∧ 0<n.factorization p then 1 else 0 := by
  rw [Nat.factorization_gcd hn (product_ne_zero B)]
  simp only [Finsupp.inf_apply,product_valuation]
  by_cases pp : p≤B
  · by_cases pv : 0<n.factorization p
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors ((mem_primes_pos n p).2 pv)
      simp [pp,pv,hpr,min_eq_right (show 1≤n.factorization p by omega)]
    · have v : n.factorization p=0 := by omega
      simp [v]
  · simp [pp]

theorem valuations_below_pow2 (n K : ℕ) (hn : n≠0) (hb : n<2^K)
    (p : ℕ) : n.factorization p≤K := by
  by_contra h
  have pv : 0<n.factorization p := by omega
  have pr : p.Prime := Nat.prime_of_mem_primeFactors ((mem_primes_pos n p).2 pv)
  have d : p^(n.factorization p)∣n := (pr.pow_dvd_iff_le_factorization hn).2 le_rfl
  have a := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show K≤n.factorization p by omega)
  have b := Nat.pow_le_pow_left pr.two_le (n.factorization p)
  exact (not_le_of_gt hb) (a.trans (b.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d)))

theorem exact_powerful_test (n B X K : ℕ) (hn : n≠0)
    (lim : n≤X ∧ X<(B+1)^5) (hK : n<2^K) :
    let g := n.gcd (primeProduct B)
    let r := n / n.gcd (g^K)
    powerful n ↔ g^2∣n ∧ ((∃ a : ℕ,r=a^2) ∨ (∃ a : ℕ,r=a^3)) := by
  dsimp
  let g := n.gcd (primeProduct B)
  let r := n / n.gcd (g^K)
  have hg : g≠0 := by
    intro z
    have v := Nat.gcd_dvd_left n (primeProduct B)
    change g∣n at v
    exact hn (by simpa [z] using v)
  have hd : n.gcd (g^K)∣n := Nat.gcd_dvd_left _ _
  have hr : r≠0 := by
    intro hz
    have mul := Nat.div_mul_cancel hd
    change r*n.gcd (g^K)=n at mul
    exact hn (by simpa [hz] using mul.symm)
  have D (p : ℕ) := strip_small_prime_radical n g B K hn hg (gcd_radical n B hn)
    (valuations_below_pow2 n K hn hK) p
  have G := small_prime_radical n g B hn hg (gcd_radical n B hn)
  change powerful n ↔ g^2∣n ∧ ((∃ a : ℕ,r=a^2) ∨ (∃ a : ℕ,r=a^3))
  constructor
  · intro H
    refine ⟨G.2 (fun p _ hp => H p ((mem_primes_pos n p).2 hp)),?_⟩
    apply rough_square_or_cube r B X hr
    · exact ⟨(Nat.div_le_self _ _).trans lim.1,lim.2⟩
    · intro p hp
      have v := (mem_primes_pos r p).1 hp
      have zz := D p
      change r.factorization p = _ at zz
      rw [zz] at v
      by_contra h
      have h' : p≤B := by omega
      simp [h'] at v
    · intro p hp
      have v := (mem_primes_pos r p).1 hp
      have z := D p
      change r.factorization p = _ at z
      rw [z] at v ⊢
      by_cases h : p≤B
      · simp [h] at v
      · simp [h] at v ⊢
        exact H p ((mem_primes_pos n p).2 v)
  · rintro ⟨H,S⟩ p hp
    have nv := (mem_primes_pos n p).1 hp
    by_cases h : p≤B
    · exact G.1 H p h nv
    · have rr := D p
      change r.factorization p = _ at rr
      simp [h] at rr
      have v : p∈r.primeFactors := (mem_primes_pos r p).2 (by omega)
      have A : powerful r := by
        rcases S with ⟨a,ha⟩|⟨a,ha⟩
        · rw [ha]; exact square_powerful a
        · rw [ha]; exact cube_powerful a
      simpa [rr] using A p v

#print axioms exact_powerful_test

theorem product_remainder_leaf (P pack n : ℕ) (divides : n∣pack) :
    (P % pack) % n = P % n := Nat.mod_mod_of_dvd P divides

theorem gcd_leaf_remainder (P n : ℕ) : n.gcd (P % n) = n.gcd P := by
  calc
    n.gcd (P % n) = (P % n).gcd n := Nat.gcd_comm _ _
    _ = n.gcd P := (Nat.gcd_rec n P).symm

#print axioms product_remainder_leaf
#print axioms gcd_leaf_remainder
end PowerfulBatch
