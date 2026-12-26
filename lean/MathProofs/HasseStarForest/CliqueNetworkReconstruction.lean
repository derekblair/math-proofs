import MathProofs.HasseStarForest.CliqueNetworkResidue
import MathProofs.HasseStarForest.McliqueReconstruction

/-!
# Reading the clique count off the oracle

Theorem I gives the number of linear extensions of a network's query poset modulo a prime `p`
above the prime bound as `(K! ∏ d)⁻¹ u (-1) ^ (4m + k + 1)` times the number of multicolored
cliques, with `n! = p ^ K u` for the number `n` of labels.  Everything but the count is known
to the reduction: `oracleUnit` is `n! / p ^ K`, determined by the query (`oracleUnit_spec`), and
`K! ∏ d` is nonzero modulo `p` since `K < p` and every item's size is below the total size,
which is below `p` (`factorial_ne_zero`, `prod_d_ne_zero`).  So the count's residue is read off
the oracle's answer by `decoder` (`decoder_eq`), and with `k` distinct primes above the prime
bound of the network the count is the Chinese remainder lift of the decoded answers
(`mcliqueCount_eq_crtLift_of_decoder`); the prime search supplies such primes
(`exists_primes_eq_crtLift`).
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut SignedFilter IntervalStarOracleSize OracleResidue StanleyIdentity
  HasseStarForest.ChineseRemainder HasseStarForest.McliqueReconstruction

/-! ### Units modulo the prime -/

/-- A positive natural number below the prime `p` is nonzero modulo `p`. -/
theorem natCast_ne_zero {p : ℕ} [Fact p.Prime] {i : ℕ} (h0 : 0 < i) (hi : i < p) :
    ((i : ℕ) : ZMod p) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff i p).mp h
  have hcpos : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ h0)
  have : p * 1 ≤ p * c := Nat.mul_le_mul_left p hcpos
  simp only [Nat.mul_one] at this
  omega

/-- `K!` is nonzero modulo a prime above `K`. -/
theorem factorial_ne_zero {p : ℕ} [Fact p.Prime] {K : ℕ} (hK : K < p) :
    ((Nat.factorial K : ℕ) : ZMod p) ≠ 0 := by
  have hpp : p.Prime := Fact.out
  simp only [ne_eq, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hpp]
  omega

/-- Reading a residue scaled by known units and a sign: if `E = F⁻¹ u (s c)` with `F`, `u`
nonzero and `s² = 1`, then `s (u⁻¹ (F E)) = c`. -/
theorem decode_of_eq {R : Type*} [Field R] {F u s c E : R} (hF : F ≠ 0) (hu : u ≠ 0)
    (hs : s ^ 2 = 1) (h : E = F⁻¹ * u * (s * c)) : s * (u⁻¹ * (F * E)) = c := by
  rw [h]
  calc
    s * (u⁻¹ * (F * (F⁻¹ * u * (s * c)))) = s * ((u⁻¹ * u) * (s * c)) := by
      rw [show F * (F⁻¹ * u * (s * c)) = (F * F⁻¹) * (u * (s * c)) from by ring]
      rw [mul_inv_cancel₀ hF, one_mul]
      ring
    _ = s * (s * c) := by rw [inv_mul_cancel₀ hu, one_mul]
    _ = c := by rw [← mul_assoc, ← pow_two, hs, one_mul]

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

/-- The product of the item sizes is nonzero modulo a prime above every size. -/
theorem prod_d_ne_zero {p : ℕ} [Fact p.Prime] (hp : ∀ e, net.d e < p) :
    ((∏ e, net.d e : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun e _ => natCast_ne_zero (d_pos net e) (hp e)

/-- A prime above the prime bound exceeds every item size. -/
theorem d_lt_of_prime_bound {p : ℕ}
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) (e : net.Item) :
    net.d e < p := by
  have h := Finset.single_le_sum (f := fun e => ((net.d e : ℕ) : ℤ)) (fun _ _ => by positivity)
    (Finset.mem_univ e)
  have hT : 0 ≤ net.T := le_of_lt (T_pos net)
  have h' : ((net.d e : ℕ) : ℤ) ≤ ∑ e' ∈ Finset.univ, ((net.d e' : ℕ) : ℤ) := h
  exact_mod_cast (show ((net.d e : ℕ) : ℤ) < (p : ℤ) by omega)

/-! ### The unit of the query -/

/-- The number of labels of the query poset for the prime `p`. -/
noncomputable abbrev oracleSize (net : Network k G) (p : ℕ) : ℕ :=
  Fintype.card (Oracle p net.T net.dst net.d)

/-- The unit of Theorem I for the prime `p`: `n! / p ^ K`, where `n` is the number of labels of
the query poset and `K` its number of anchors. -/
noncomputable def oracleUnit (net : Network k G) (p : ℕ) : ℕ :=
  (oracleSize net p).factorial / p ^ (1 + 2 * net.m + k)

/-- Under the hypotheses of Theorem I, `n! = p ^ K * oracleUnit` and the unit is nonzero
modulo `p`. -/
theorem oracleUnit_spec {p : ℕ} [Fact p.Prime] (hU : 1 ≤ net.U) (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    (oracleSize net p).factorial = p ^ (1 + 2 * net.m + k) * oracleUnit net p ∧
      ((oracleUnit net p : ℕ) : ZMod p) ≠ 0 := by
  obtain ⟨u, hu, hz, _⟩ := extensionCount_residue_zmod net hU hKp hp
  have hpp : p.Prime := Fact.out
  have hpos : 0 < p ^ (1 + 2 * net.m + k) := Nat.pow_pos hpp.pos
  have hdvd : p ^ (1 + 2 * net.m + k) ∣ (oracleSize net p).factorial := ⟨u, hu⟩
  have heq : oracleUnit net p = u := by
    unfold oracleUnit
    refine (Nat.div_eq_iff_eq_mul_left hpos hdvd).mpr ?_
    rw [hu]
    ring
  rw [heq, hu]
  exact ⟨rfl, hz⟩

/-! ### The decoder -/

/-- The residue of the number of multicolored cliques read off the oracle's answer `e` at the
prime `p`: `e` times the units `(K! ∏ d)⁻¹` and `u⁻¹`, times the fixed sign. -/
noncomputable def decoder (net : Network k G) (p : ℕ) [Fact p.Prime] (e : ℕ) : ℕ :=
  (((((-1 : ℤ) ^ (4 * net.m + k + 1) : ℤ) : ZMod p) *
    (((oracleUnit net p : ℕ) : ZMod p)⁻¹ *
      (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e : ℕ) : ℕ) : ZMod p) *
        ((e : ℕ) : ZMod p))))).val

theorem decoder_lt (net : Network k G) (p : ℕ) [Fact p.Prime] (e : ℕ) : decoder net p e < p :=
  ZMod.val_lt _

/-- **Reading the oracle.**  The number of multicolored cliques modulo `p` is the decoder's
value at the number of linear extensions of the query poset. -/
theorem decoder_eq (hU : 1 ≤ net.U) {p : ℕ} [Fact p.Prime] (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    decoder net p (extensionCount net.src net.dst net.d net.T p) = mcliqueCount G % p := by
  obtain ⟨u, hu, hz, hres⟩ := extensionCount_residue_zmod net hU hKp hp
  have hpp : p.Prime := Fact.out
  have hpos : 0 < p ^ (1 + 2 * net.m + k) := Nat.pow_pos hpp.pos
  have h1 := (oracleUnit_spec net hU hKp hp).1
  have heq : oracleUnit net p = u := Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans hu)
  have hprod := prod_d_ne_zero net (d_lt_of_prime_bound net hp)
  have hF : (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e : ℕ) : ℕ) : ZMod p)) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (factorial_ne_zero (by omega)) hprod
  have hsq : ((((-1 : ℤ) ^ (4 * net.m + k + 1) : ℤ) : ZMod p)) ^ 2 = 1 := by
    push_cast
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hres' : ((extensionCount net.src net.dst net.d net.T p : ℕ) : ZMod p) =
      (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e : ℕ) : ℕ) : ZMod p))⁻¹ *
        ((u : ℕ) : ZMod p) *
        (((((-1 : ℤ) ^ (4 * net.m + k + 1) : ℤ) : ZMod p) *
          ((mcliqueCount G : ℕ) : ZMod p))) := by
    rw [hres]
    congr 1
    push_cast
    ring
  have key := decode_of_eq (R := ZMod p) hF hz hsq hres'
  simp only [decoder]
  rw [heq, ← ZMod.val_natCast p (mcliqueCount G), key]

/-! ### Reconstruction from `k` primes -/

/-- The prime bound of the network, as a natural number: a prime above it exceeds the number of
anchors, the supply plus one plus the total size, and the code bound `N`. -/
def primeBound (net : Network k G) : ℕ :=
  2 + (1 + 2 * net.m + k) + (net.W * (net.H + 2 * net.m) + net.U + 1 + ∑ e, net.d e) + G.N

theorem N_lt_primeBound : G.N < primeBound net := by
  unfold primeBound
  omega

/-- A prime above the prime bound meets the three prime conditions of the reduction. -/
theorem lt_of_primeBound_lt {p : ℕ} (h : primeBound net < p) :
    1 + 2 * net.m + k < p ∧
      net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ) ∧ G.N < p := by
  have hT : 0 ≤ net.T := le_of_lt (T_pos net)
  have hsum : 0 ≤ ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  unfold primeBound at h
  refine ⟨by omega, ?_, by omega⟩
  rw [show net.T = ((net.W * (net.H + 2 * net.m) + net.U : ℕ) : ℤ) from rfl]
  push_cast
  exact_mod_cast
    (show net.W * (net.H + 2 * net.m) + net.U + 1 + ∑ e ∈ Finset.univ, net.d e < p by omega)

/-- **The oracle determines the count.**  For `k` distinct primes above the prime bound of the
network, the number of multicolored cliques is the Chinese remainder lift of the decoded
answers, the answers being the numbers of linear extensions of the query posets. -/
theorem mcliqueCount_eq_crtLift_of_decoder (net : Network k G) (hk : 0 < k) (hU : 1 ≤ net.U)
    (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hb : ∀ i, primeBound net < p i) :
    crtLift p (fun i => @decoder k G net (p i) ⟨hp i⟩
      (extensionCount net.src net.dst net.d net.T (p i))) hp hinj = mcliqueCount G := by
  have hb' := fun i => lt_of_primeBound_lt net (hb i)
  refine mcliqueCount_eq_of_mod (G := G) hk p hp hinj
    (fun i => (hb' i).2.2) (crtLift_lt p _ hp hinj) fun i => ?_
  simp only [crtLift_mod]
  rw [@decoder_eq k G net hU (p i) ⟨hp i⟩ (hb' i).1 (hb' i).2.1]
  simp

/-- With the primes of the search: above the prime bound there are `k` distinct primes, each at
most `2 ^ k` times it, whose lift of the decoded answers is the number of multicolored
cliques. -/
theorem exists_primes_eq_crtLift (net : Network k G) (hk : 0 < k) (hU : 1 ≤ net.U) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ k * primeBound net) ∧
      crtLift p (fun i => @decoder k G net (p i) ⟨hp i⟩
        (extensionCount net.src net.dst net.d net.T (p i))) hp hinj = mcliqueCount G := by
  obtain ⟨p, hp, hinj, hlt, hle⟩ :=
    HasseStarForest.PrimeSearch.exists_primes (primeBound net) (by unfold primeBound; omega) k
  exact ⟨p, hp, hinj, hle, mcliqueCount_eq_crtLift_of_decoder net hk hU p hp hinj hlt⟩

end HasseStarForest.CliqueNetwork
