import MathProofs.Erdos366.Pell
import MathProofs.Erdos366.Primes

/-!
# A finite certificate for the square cyclotomic branch

For each relevant multiplier `e > 2`, the kernel checks an index `m` with
`e ∣ W_m` and `e³ ∤ 8 W_m`. If `e` first divides `C_k`, the addition laws
force `C_k ∣ W_m`. The equation for the cube root would then imply the
opposite divisibility. This test requires neither an order calculation
in a finite field nor large square-root evaluations.

The three counts and the obstruction certificates are unconditional.
The final exclusion uses the two external hypotheses of `pell_test_iff`.
-/

namespace Erdos366.PellCheck

/-- Read at most `f` binary digits of the index using Pell doubling and
the one-step recurrence. The test checks the bit bound explicitly. -/
private def fast (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | f + 1 =>
    let (a, b) := fast (Nat.div n 2) f
    let c := Nat.add (Nat.mul a a) (Nat.mul 3 (Nat.mul b b))
    let w := Nat.mul 2 (Nat.mul a b)
    bif Nat.beq (Nat.mod n 2) 0 then (c, w)
    else (Nat.add (Nat.mul 2 c) (Nat.mul 3 w), Nat.add c (Nat.mul 2 w))

/-- A proposed index for a factor. The proposed values need no period
or primality guarantee because `excludes` tests both divisibilities directly. -/
private def period (p : ℕ) : ℕ :=
  bif Nat.beq p 1 then 1 else bif Nat.beq p 2 then 2 else
  bif Nat.beq (Nat.mod p 12) 1 then Nat.sub p 1 else Nat.add p 1

private def witness (n : ℕ) : List ℕ → ℕ
  | [] => period n
  | p :: ps =>
    bif Nat.beq (Nat.mod n p) 0 then Nat.mul (period p) (witness (Nat.div n p) ps)
    else witness n ps

private def excludes (e : ℕ) : Bool :=
  let m := witness e [2, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]
  let w := (fast m 15).2
  Nat.ble m 32767 && Nat.beq (Nat.mod w e) 0 &&
    !(Nat.beq (Nat.mod (Nat.mul 8 w) (Nat.pow e 3)) 0)

/-- Accumulate the primorial and twice the product of primes congruent
to one modulo three. -/
private def tab : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | k + 1 =>
    let (a, b) := tab k
    let n := Nat.add k 1
    bif Nat.beq (Nat.gcd a n) 1 then
      (Nat.mul a n, bif Nat.beq (Nat.mod n 3) 1 then Nat.mul b n else b)
    else (a, b)

-- The kernel recomputes these constants in `table_checked`.
private def pr : ℕ :=
  0x1dcf29f2b1860c4bea4dfa821fc7e38f0beed4d59b3408ff58c66bb21b2c758c7f7e2075a5011bd8244e7e056f5a74c244cbbd11a995980395503d3b2f143911e6c9573e8c385322a64ba44059905202ab85661ec426b084b4353d3f9cd3f69d5039256a9e18dd4ee79144d354c0f3552577defab15b11ab1b1b1b2e354d97d433ef6b5b658a6f67093fe0d07594b978c0a3feb900816da9117b72fcf798114365311acba13bd5e3b4b0727bb0b1af41cae11777e2dd1999fda0e9963a42a43566e4e51988673942a699a1d28f910c105b2e8554da9a54a07bc691fc5a5a073dee773d30645958644cc509ba78c6f3ecc4214e6871728f26ba5f9815d57acac2ea80c90ddcb85a7623dcfb9de3f86f52a254fcc35bc590b60d7b7c042fc18d706124b19e9ce36350140758df8781b499fa96fb415fa9bb07d3bb3f9f403bf615a9b872b25648d19cdea9fc929d9f4a56914496d5c8629c969b468e8ac6d196fcfe1286f8877afd579d6aa3a4f8cf056a8158753578a21a49a4af92df820233831b6fe2b14e765c863c0de31f7f9343bc80c8c4a2f0b81c8d1a0f300c3b2cb1e60771d93a6066a3e953afe74c13e2bce8c81a90e26f8c02fd62e97cb6d6aee8368a0160cc430d4f06ad38f72d213b2d0571f6b6d0536de7c96906784213ccc29fd7f66c09518def64216d08aa9233495148ec6aa35d6be8e03dae39a7cbc3fdf18dad8254f0e30c3c6bd950e1348ca870d0892f3307a1ebd0bf5203f1408327e7ac7ef60e9eafb6b06c4049f76028af618d0996c27d24bff070059ea2601751ef26219e6692754d23f8a2689bfc16b49ac73b5cdbc3a7e5b75f0b035b187541f960b0362196b2d4087b8d2dad1210b042abdc00c098274ef91e3061c78af54081c6d619515c68e0f1db37ecdaba44b6a8381014f7b9dd2215c907a2428e85fe558f8a88a4bd8a89ca70398cc1192326717eb51056b18c4e6b1136a5e439e1e160e8138326d57608edae1d3625d80a4f66848b71a7f54c626efd2a725aaa977fb6d597c563901bcb577bca18f7521f96cf30343e46cd0e98f561d17981117223dd110136530b3c1676cf144ad6e70dcf14cc1c5ff8b89978b54d394d77e42d8301415c650c53d7d897488d5364dfdae96a73907dcaa3650b36e75f6932f9b674202ea6a6ab3cc40e883aea56d4dcd31d5ee368da9bca70b27d1b94ede3971c446950bf80e6504a9de7dd826f6d2be7c121910724fbc8ece9633bb916252089ce7201db5ba954623ecdab08ddf5e9950544514254918dc2a49c567b42db698ea7c2494e1b321851eac1618642d5d02d54729393824355f2b44193ff173ebd181ebae4646d033a00ce65fcadaefee0d621ea9af6d0ee374bed57d3c2924b8887008a4d4b04890079044cb932dce5b079845f2d6e9a3ecdc42602d5a25ce9268b32c8541fa322a8d8bf5a76795a72f29b8dd9d34b0c0cee332ac9115831264b59dbbd32a087df61f085f4cfad765341410e11d5bce76a4430a6a789facc1bfb46dc5412e1fad589c491e0ba4be2f295685af2afcd6d8d49f804aa8bb585dc3d34da2f9d5857134567438d0ab4e62f254c40eab21274931344e6d31c608a4060ef2b6da6e0966ff163b5d26f1f69bea023ac2c1607879baddb116e92ea6cd4ff9376b42ff09c3110f8f7893eb5def1e9cfa8e688070c78178fdb719774d00287afb693ac06596162b41a5bec947ebb13fe1f54fa2c8212d73b46ec39987fa5269a2ce5132fc10a42a75c799499c9590503c00939c305f3fa0e744071dfad63e01c66ee82921f91dd0abaa60bb95507ce8b777053578f392b02d4f8bea970907ab229152dc98112840808c16a27140cb2dc9544ea2fc015c6e99c3fe31b76a218932958fff4e35df3590fb4086ce054c212a4c4f521428fc79b877268490dd1b5f833561ecd9b623723d4f30b488bd1908e81cf571484d7e9c28c472c15d8144efe1332c5beb3f5e10d573e8c0fd15ea1fde15f728ff39f92af4c6e56520f5d45cff480f07b430574813a8cab73d8608a962a8b48e71bc6a0059cff41f1438524da8beb07b0ed4e07ab32e3b00f362d2991f6b7db8c6029f07bb62728391310bb906e2feff20b67612c444f1ec641f42477d4f12a3f87042f00262ef637a96c465c1d32951cf44349a794f66395ebcbc46ec40381f8f3a8605741f3c7849d469e51983a9d09e9dca379d7f4105abb2906342d3fbb7b3a68fa4d6db0ff83efac965af7720b7949c3eb52dd2654165f1430955a0f540dc7b79d3dc2112af74004a7a856ee3d854446f3a4d594ec22486745cd1fbc9f4e36827b491bd9452971d780dc37a8590f2efb03619f7df79497aeb8ef8d1d7af0f576758004d9aa573a5d6571a57097741d4e552c46dec2a4ef0660b7471957fc4da8a780ab3e401eeac9e79a4ef2f72098f16129affdd72db08e38af3a2ee0fcca56242b11d5cf8a76bc1b9ac4c518dde57fb8c53680e0099eb459196197104a4d2649ecf35166

private def special : ℕ :=
  0x17c7f969f0e619dfc98d96286ef2e6ac2c3036ea770657acea070db19644949c084230519da91a1085d61491f2c16418bc8a8fcd94d38deb8fc22c4dad83d6e17a2a5c61361ef18d4c3adee1925ab005c4dbf87e2d97280fd6cf43ed3c6a3186d29967022ceef5d64208540a733eba748b57acc2b7425dfa88d6aff88edfdf91ab35a4e76daa0158feff308eae4a1c9f09efff28574c6f708f8e91c03ff7473465fb12c1d532ee21b477925535d1b5f67470050a992d024039d0805c4e3a9372d39c82afe7152f4298a28de6bdf0b2ece593074dfc8d7c88808d2d0a5946874ece1fce787370cfdfdc3ddad6044ff9691a2bbb4d259e1f602082ee4a7f7811b93fa97a14c02cbbc52de224c8935e94982a3103cf525867a87b1ab41396d42b91f3dd962c48a42effbd2b6a583ed726c0f187c7b4dc6c32878b5f71c9308ad4ca6c7681e58ab6efa896dbd54e8088bf302a033473d6cb11f2fba3c27dfe7ef0b0d350c8cf2b34f2b0d7a6998110f7d89659aeac09776aabe14e704b8183011f2cdff86f331d65a0a00af36cb295a1463624cb1805e6306be5040a78ea43f80bae6ae22efbf0b203d245cbbe4f6758ce29d3f0a458a2d19c7ababe8aec6584d3fb8664a3ee4780ef4451c02083f3f04334a67b27046c3281b01866ddcad50301c116adc559e5cee7233f0fe553fc902516f77379f64d348436cf07a844836dd275a2aa8fb5176b7b6ebde9a192725722ee60f202a4d3f7eb79ad3b0af98a9f264cee466dc2af9feebffdbc2586681468d0cf34b9fedb220a02cc4add9b7368ecf82cc3d58106889e11b1843da966b892e6ae691bc3b13ac4b6ba7e7e099f93a179fe8bf56ad6856ff4e032417f19fcd430f3c3c030a99ab8a852d751e6d59d08bf0478fc20d922c2e00f8f013f1771601b72003055786835074ff30d16a1a2d84bddc6165cc5f1d597156006bfc3a52a8a1574682655bf5dfe7a4b32782f39da9bfa3456eecf272b0eec497105a2f2dd70338078544809e5f0647b5fae8a5bc41b7977daee8e829795e2755af14491eb633b1fa6a56f7d4eb136517034535b4a149c676bb94086f879b32583793b6f66b9469a1845410f9a10a8b93fb9c52afd3b893f1f3a432cbc22ca152b85f8edd80c566063ae45feeb355f0f091204667ff9becb26bea3cd36937f53ccbb5d52a29c506bdd46b9cd19916620eb3cc67b1c1f7ff57ec70afd1bd6fa87cafd0399fe96ab7540b3c71a44b5f4567e

private def accepted (e : ℕ) : Bool :=
  (Nat.ble e 10000 || Nat.beq (Nat.mod e 2) 0) && Nat.beq (Nat.mod special e) 0

/-- If `e` first divides `C_k`, every zero of `W` modulo `e` occurs at an
index where `C_k` itself divides `W`. Subtracting two steps of length
`k` preserves the zero, and gives the divisibility over the integers. -/
theorem lift_period {e k m : ℕ} (he : 1 < e) (h : PellLeast e k)
    (hd : e ∣ pellW m) : pellC k ∣ pellW m := by
  have h3 : e.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun he' => three_not_dvd_pellC k (he'.trans h.2.1))).symm
  have hwe := (pell_coprime k).of_dvd_left h.2.1
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm]
    have hkm : k ≤ m := by
      by_contra! hmk
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hmk.le
      have hca := h.2.1
      rw [ha, (pell_add m a).1] at hca
      have hc : e.Coprime (pellC m) := (pell_coprime m).symm.of_dvd_left hd
      have hd' := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 3) (pellW a))).mpr hca)
      have := h.2.2 a (by omega) hd'
      omega
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [(pell_add k a).2] at hd ⊢
    have hca := hwe.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left h.2.1 (pellW a))).mpr hd)
    have ha : 0 < a := by
      by_contra! ha
      rw [Nat.eq_zero_of_le_zero ha, pellC_zero] at hca
      exact he.not_ge (Nat.le_of_dvd (by decide) hca)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (h.2.2 a ha hca)
    rw [(pell_add k b).1] at hca ⊢
    have hw' := (h3.mul_right hwe).dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h.2.1 (pellC b))).mpr hca)
    have hb := ih b (by have := h.1; omega) hw'
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right hb _)) _) (dvd_mul_right _ _)

/-- Odd primes of `e` divide `d`, hence their cubes divide `x³-1`.
Coprimality removes all factors except `C_k`. -/
private theorem cube_divides {d e k m : ℕ} (he : 1 < e) (hs : Squarefree e)
    (hed : e ∣ 2 * d) (hk : 2 ≤ k) (hl : PellLeast e k) (hx : 2 ≤ pellX k)
    (hd : d ^ 3 ∣ pellX k ^ 3 - 1) (hm : e ∣ pellW m) :
    e ^ 3 ∣ 8 * pellW m := by
  have hcw := lift_period he hl hm
  by_cases hz : 8 * pellW m = 0
  · simp [hz]
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hs.ne_zero) hz).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hpe : p ∣ e
  · rw [Nat.factorization_eq_one_of_squarefree hs hp hpe, mul_one,
      ← hp.pow_dvd_iff_le_factorization hz]
    by_cases h2 : p = 2
    · rw [h2]; exact dvd_mul_right _ _
    have hpd : p ∣ d := (hp.dvd_mul.mp (hpe.trans hed)).resolve_left
      (fun hd' => h2 (((Nat.dvd_prime Nat.prime_two).mp hd').resolve_left hp.ne_one))
    have hpc := hpe.trans hl.2.1
    have hp3 : p ≠ 3 := fun h' => three_not_dvd_pellC k (h' ▸ hpc)
    have h3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
      (fun h' => hp3 (((Nat.dvd_prime Nat.prime_three).mp h').resolve_left hp.ne_one))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hw : p.Coprime (pellW j) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hg := Nat.dvd_gcd hpc h
      rw [pell_gcd] at hg
      exact h2 (((Nat.dvd_prime Nat.prime_two).mp (hg.trans (Nat.gcd_dvd_left _ _))).resolve_left
        hp.ne_one)
    let x := pellX (j + 1)
    change 2 ≤ x at hx
    have hfac : x - 1 = 3 * pellC (j + 1) * pellW j := by
      have heq : 2 * x + 1 = 3 * pellW (2 * j + 1) := by
        have hp' := (pell_parity (2 * j + 1)).2
        unfold x pellX
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        omega
      rw [pellW_odd] at heq
      apply Nat.sub_eq_of_eq_add
      nlinarith only [heq]
    have hx1 : p ∣ x - 1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpc _) _
    have hcyc : p.Coprime (x ^ 2 + x + 1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have heq : x ^ 2 + x + 1 = (x - 1) * (x + 2) + 3 := by
        zify [show 1 ≤ x by omega]
        ring
      rw [heq] at h
      exact (hp.coprime_iff_not_dvd.mp h3)
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hx1 _)).mpr h)
    have hdx : p ^ 3 ∣ x ^ 3 - 1 := (pow_dvd_pow_of_dvd hpd 3).trans hd
    have hdiff : x ^ 3 - 1 = (x ^ 2 + x + 1) * (x - 1) := by
      have hxl : 1 ≤ x := by omega
      have hxl' : 1 ≤ x ^ 3 := by exact Nat.one_le_pow _ _ hxl
      zify [hxl, hxl']
      ring
    rw [hdiff, hfac] at hdx
    have hc := (h3.pow_left 3).dvd_of_dvd_mul_left ((hw.pow_left 3).dvd_of_dvd_mul_right
      ((hcyc.pow_left 3).dvd_of_dvd_mul_left hdx))
    exact dvd_mul_of_dvd_right (hc.trans hcw) _
  · simp [Nat.factorization_eq_zero_of_not_dvd hpe]

private theorem fast_eq {n f : ℕ} (hn : n < 2 ^ f) :
    fast n f = (pellC n, pellW n) := by
  induction f generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega]; rfl
  | succ f ih =>
    rw [pow_succ] at hn
    rw [fast, show Nat.div n 2 = n / 2 from rfl, show Nat.mod n 2 = n % 2 from rfl,
      ih (n := n / 2) (by omega)]
    let j := n / 2
    have hd : n = j + j + n % 2 := by unfold j; omega
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have he : n = j + j := by omega
      simp only [h, show Nat.beq 0 0 = true by rfl, Bool.cond_true, Nat.mul_eq, Nat.add_eq]
      rw [show pellC n = pellC (j + j) from congrArg pellC he,
        show pellW n = pellW (j + j) from congrArg pellW he, (pell_add j j).1, (pell_add j j).2]
      dsimp only [j]
      congr 1 <;> ring
    · have he : n = j + j + 1 := by omega
      simp only [h, show Nat.beq 1 0 = false by rfl, Bool.cond_false, Nat.mul_eq, Nat.add_eq]
      rw [show pellC n = pellC (j + j + 1) from congrArg pellC he,
        show pellW n = pellW (j + j + 1) from congrArg pellW he, pellC_succ, pellW_succ,
        (pell_add j j).1, (pell_add j j).2]
      dsimp only [j]
      congr 1 <;> ring

private theorem excludes_spec {e : ℕ} (h : excludes e = true) :
    ∃ m : ℕ, e ∣ pellW m ∧ ¬e ^ 3 ∣ 8 * pellW m := by
  let m := witness e [2, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]
  change (Nat.ble m 32767 && Nat.beq ((fast m 15).2 % e) 0 &&
    !(Nat.beq (8 * (fast m 15).2 % e ^ 3) 0)) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  rw [fast_eq (n := m) (f := 15) (by omega)] at h
  refine ⟨m, Nat.dvd_of_mod_eq_zero h.1.2, fun hd => ?_⟩
  have hne := h.2
  change Nat.beq (8 * pellW m % e ^ 3) 0 = false at hne
  rw [Nat.mod_eq_zero_of_dvd hd] at hne
  contradiction

private def goodPrimes (n : ℕ) := (primeRange 0 n).filter fun p => p % 3 = 1
private def goodProduct (n : ℕ) := ∏ p ∈ goodPrimes n, p

private theorem mem_good {n p : ℕ} :
    p ∈ goodPrimes n ↔ p.Prime ∧ p ≤ n ∧ p % 3 = 1 := by
  simp only [goodPrimes, primeRange, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun h => ⟨h.1.2, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1.pos, h.2.1⟩, h.1⟩, h.2.2⟩⟩

private theorem next_prime (k : ℕ) (hk : k ≠ 0) :
    Nat.beq (Nat.gcd (primorial k) (k + 1)) 1 = true ↔ (k + 1).Prime := by
  rw [Nat.beq_eq]
  constructor
  · intro h
    by_contra hnp
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : k + 1 ≠ 1)
    have hle : p ≤ k := by
      have := Nat.le_of_dvd (Nat.succ_pos k) hd
      have : p ≠ k + 1 := by rintro rfl; contradiction
      omega
    have hp' : p ∣ primorial k := by
      rw [primorial_eq]
      exact (dvd_primeProduct_iff hp).mpr ⟨hp.pos, hle⟩
    exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hp' hd)
  · intro h
    rw [Nat.gcd_comm]
    exact h.coprime_iff_not_dvd.mpr (by simp [primorial_eq, dvd_primeProduct_iff h])

private theorem goodProduct_succ (k : ℕ) :
    goodProduct (k + 1) =
      if (k + 1).Prime ∧ (k + 1) % 3 = 1 then (k + 1) * goodProduct k else goodProduct k := by
  by_cases h : (k + 1).Prime ∧ (k + 1) % 3 = 1
  · have he : goodPrimes (k + 1) = insert (k + 1) (goodPrimes k) := by
      ext p
      rw [Finset.mem_insert, mem_good, mem_good]
      by_cases hp : p = k + 1
      · simp [hp, h.1, h.2]
      · simp [hp, show p ≤ k + 1 ↔ p ≤ k by omega]
    rw [ite_eq_left h, goodProduct, goodProduct, he, Finset.prod_insert (by simp [mem_good])]
  · have he : goodPrimes (k + 1) = goodPrimes k := by
      ext p
      rw [mem_good, mem_good]
      by_cases hp : p = k + 1
      · simp [hp, h]
      · rw [show p ≤ k + 1 ↔ p ≤ k by omega]
    rw [ite_eq_right h, goodProduct, goodProduct, he]

private theorem tab_eq (k : ℕ) : tab k = (primorial k, 2 * goodProduct k) := by
  induction k with
  | zero => simp [tab, primorial, goodProduct, goodPrimes, primeRange]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      rw [tab, ih, goodProduct_succ]
      simp [primorial, includePrime]
    rw [tab, ih, goodProduct_succ, primorial, includePrime]
    simp only [Nat.mul_eq, Nat.add_eq, Bool.cond_eq_ite, Nat.beq_eq, beq_iff_eq,
      show ∀ n : ℕ, Nat.mod n 3 = n % 3 from fun _ => rfl]
    have h := next_prime k hk
    rw [Nat.beq_eq] at h
    by_cases hp : (k + 1).Prime
    · by_cases hm : (k + 1) % 3 = 1
      · simp [h.mpr hp, hp, hm, mul_comm, mul_left_comm]
      · simp [h.mpr hp, hp, hm]
    · simp [mt h.mp hp, hp]

private theorem support_dvd {d : ℕ} : pellSupport d ∣ 2 * d := by
  unfold pellSupport
  exact mul_dvd_mul dvd_rfl ((Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))

private theorem support_bound {d n : ℕ} (h : d ≤ n) :
    pellSupport d ∣ 2 * goodProduct n := by
  unfold pellSupport goodProduct
  refine mul_dvd_mul dvd_rfl (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  intro p hp
  obtain ⟨hm, hmod⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp', hpd, hd⟩ := Nat.mem_primeFactors.mp hm
  exact mem_good.mpr ⟨hp', (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd).trans h, hmod⟩

private theorem good_dvd {q n : ℕ} (h : q ∣ goodProduct n) :
    Squarefree q ∧ pellSupport q = 2 * q := by
  have hdiv : goodProduct n ∣ primeProduct 0 n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hsq := (primeProduct_squarefree 0 n).squarefree_of_dvd (h.trans hdiv)
  have he : (q.primeFactors.filter fun p => p % 3 = 1) = q.primeFactors := by
    refine Finset.filter_true_of_mem ?_
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp'' : p ∈ (goodProduct n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp', hd.trans h, ne_zero_of_dvd_ne_zero
        (primeProduct_squarefree 0 n).ne_zero hdiv⟩
    rw [goodProduct, Nat.primeFactors_prod (fun _ hh => (mem_good.mp hh).1)] at hp''
    exact (mem_good.mp hp'').2.2
  exact ⟨hsq, by rw [pellSupport, he, Nat.prod_primeFactors_of_squarefree hsq]⟩

/-- Multipliers in the fixed-coefficient search before any rank calculation. -/
def Relevant (e : ℕ) : Prop :=
  1 < e ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 10000 ∧ Squarefree d ∧ e ∣ pellSupport d

private theorem relevant_iff (e : ℕ) :
    Relevant e ↔ 1 < e ∧ e ≤ 20000 ∧ (e ≤ 10000 ∨ 2 ∣ e) ∧ e ∣ 2 * goodProduct 10000 := by
  constructor
  · rintro ⟨he, d, hd, hbound, _, hs⟩
    have hed := hs.trans support_dvd
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * d) hed
    refine ⟨he, by omega, ?_, hs.trans (support_bound hbound)⟩
    by_cases h2 : 2 ∣ e
    · exact .inr h2
    · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      exact .inl ((Nat.le_of_dvd hd (hc.dvd_of_dvd_mul_left hed)).trans hbound)
  · rintro ⟨he, hle, hl, hdiv⟩
    refine ⟨he, ?_⟩
    by_cases h2 : 2 ∣ e
    · obtain ⟨q, rfl⟩ := h2
      obtain ⟨hs, hp⟩ := good_dvd ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv)
      exact ⟨q, by omega, by omega, hs, hp.symm.dvd⟩
    · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      obtain ⟨hs, hp⟩ := good_dvd (hc.dvd_of_dvd_mul_left hdiv)
      exact ⟨e, by omega, hl.resolve_right h2, hs, by rw [hp]; exact dvd_mul_left _ _⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem table_checked : tab 10000 = (pr, special) := by decide +kernel

private theorem table_iff : primorial 10000 = pr ∧ 2 * goodProduct 10000 = special :=
  Prod.mk.inj ((tab_eq 10000).symm.trans table_checked)

private def sf (d : ℕ) : Bool := Nat.beq (Nat.mod pr d) 0
private def selected (e : ℕ) : Bool := Nat.ble 2 e && accepted e
private def warmed (e : ℕ) : Bool :=
  selected e || (Nat.ble 2 e && Nat.ble e 999 && sf e)

private theorem sf_iff {n : ℕ} (hn : n ≤ 10000) : sf n = true ↔ Squarefree n := by
  change Nat.beq (pr % n) 0 = true ↔ _
  rw [Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero, ← table_iff.1, squarefree_iff_dvd hn]

private theorem selected_iff {e : ℕ} (he : e ≤ 20000) : selected e = true ↔ Relevant e := by
  change (Nat.ble 2 e && ((Nat.ble e 10000 || Nat.beq (e % 2) 0) &&
    Nat.beq (special % e) 0)) = true ↔ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, ← Nat.dvd_iff_mod_eq_zero,
    ← table_iff.2, relevant_iff, he, true_and]
  rfl

private def tally (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (tally f n) (bif f (Nat.add n 1) then 1 else 0)

private theorem count_of_tally {s : Set ℕ} {n : ℕ} {f : ℕ → Bool}
    (h : ∀ x : ℕ, x ∈ s ↔ x ∈ Finset.Ioc 0 n ∧ f x = true) :
    s.ncard = tally f n := by
  have he : s = ↑((Finset.Ioc 0 n).filter fun i => f i = true) := by
    ext i
    rw [h]
    simp
  rw [he, Set.ncard_coe_finset, Finset.card_filter]
  clear h he
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, tally, Nat.add_eq, Nat.add_eq,
      Bool.cond_eq_ite]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem sf_checked : tally sf 10000 = 6083 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem selected_checked : tally selected 20000 = 1875 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem warmed_checked : tally warmed 20000 = 2322 := by decide +kernel

theorem squarefree_count : {d : ℕ | 0 < d ∧ d ≤ 10000 ∧ Squarefree d}.ncard = 6083 := by
  apply Eq.trans _ sf_checked
  apply count_of_tally
  intro d
  simp only [Set.mem_ofPred_eq, Finset.mem_Ioc]
  by_cases hd : d ≤ 10000
  · simp [hd, sf_iff hd]
  · simp [hd]

/-- Distinct multiplier count over the squarefree coefficients alone. -/
theorem relevant_count : {e : ℕ | Relevant e}.ncard = 1875 := by
  apply Eq.trans _ selected_checked
  apply count_of_tally
  intro e
  simp only [Set.mem_ofPred_eq, Finset.mem_Ioc]
  exact ⟨fun h => ⟨⟨by have := h.1; omega, ((relevant_iff e).mp h).2.1⟩,
    (selected_iff ((relevant_iff e).mp h).2.1).mpr h⟩, fun h => (selected_iff h.1.2).mp h.2⟩

/-- Distinct multipliers including the preceding small-rank validation. -/
theorem warmed_count :
    {e : ℕ | Relevant e ∨ (2 ≤ e ∧ e < 1000 ∧ Squarefree e)}.ncard = 2322 := by
  apply Eq.trans _ warmed_checked
  apply count_of_tally
  intro e
  simp only [Set.mem_ofPred_eq, Finset.mem_Ioc, warmed, Bool.or_eq_true, Bool.and_eq_true,
    Nat.ble_eq]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · have he := ((relevant_iff e).mp h).2.1
      exact ⟨⟨by have := h.1; omega, he⟩, .inl ((selected_iff he).mpr h)⟩
    · exact ⟨by omega, .inr ⟨by omega, (sf_iff (by omega)).mpr h3⟩⟩
  · rintro ⟨⟨_, he⟩, h | ⟨⟨h1, h2⟩, h3⟩⟩
    · exact .inl ((selected_iff he).mp h)
    · exact .inr ⟨h1, by omega, (sf_iff (by omega)).mp h3⟩

private def check (e : ℕ) : Bool :=
  !(Nat.ble 3 e && Nat.ble e 20000 && selected e) || excludes e

private def block (start : ℕ) : ℕ → Bool
  | 0 => check start
  | b + 1 => block start b && block (Nat.add start (Nat.pow 2 b)) b

private theorem block_spec {start b e : ℕ} (h : block start b = true) (lo : start ≤ e)
    (hi : e < start + 2 ^ b) : check e = true := by
  induction b generalizing start with
  | zero =>
    rw [pow_zero] at hi
    rw [show e = start by omega]
    exact h
  | succ b ih =>
    rw [block, Bool.and_eq_true, Nat.add_eq, Nat.pow_eq] at h
    rw [pow_succ] at hi
    by_cases hm : e < start + 2 ^ b
    · exact ih h.1 lo hm
    · exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
private theorem checked0 : block 0 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked1 : block 4096 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked2 : block 8192 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked3 : block 12288 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked4 : block 16384 12 = true := by decide +kernel

/-- For every relevant multiplier above 2 a kernel-checked witness rules
out the simultaneous divisibility that a least-index solution would force. -/
theorem multiplier_obstruction {e : ℕ} (he : 2 < e) (hr : Relevant e) :
    ∃ m : ℕ, e ∣ pellW m ∧ ¬e ^ 3 ∣ 8 * pellW m := by
  have hu := ((relevant_iff e).mp hr).2.1
  have hc : check e = true := by
    by_cases h0 : e < 4096
    · exact block_spec checked0 (by omega) (by omega)
    by_cases h1 : e < 8192
    · exact block_spec checked1 (by omega) (by omega)
    by_cases h2 : e < 12288
    · exact block_spec checked2 (by omega) (by omega)
    by_cases h3 : e < 16384
    · exact block_spec checked3 (by omega) (by omega)
    exact block_spec checked4 (by omega) (by omega)
  have h₁ : Nat.ble 3 e = true := by rw [Nat.ble_eq]; exact he
  have h₂ : Nat.ble e 20000 = true := by rw [Nat.ble_eq]; exact hu
  apply excludes_spec
  simpa [check, h₁, h₂, (selected_iff hu).mpr hr] using hc

/-- No solution in the square cyclotomic branch for squarefree
coefficients through 10,000, conditional only on the indicated
specializations of Theorem 1.1 (Cohn) and Theorem 1.2 of Michael A. Bennett
and Gary Walsh, Proc. Amer. Math. Soc. 127 (1999), 3481–3491.
See https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf. -/
theorem no_pell_solution {d : ℕ} (hd : 0 < d) (hl : d ≤ 10000) (hs : Squarefree d)
    (hCohn : ∀ X Y : ℕ, 0 < X → 0 < Y → X ^ 4 = 3 * Y ^ 2 + 1 → X ^ 2 = 2 ∨ X ^ 2 = 7)
    (hBW : ∀ e k y : ℕ, 1 < e → Squarefree e → e ∣ pellSupport d → 0 < k → 0 < y →
      pellC k = e * y ^ 2 → PellLeast e k) :
    ¬∃ x u z : ℕ, 2 ≤ x ∧ x ^ 2 + x + 1 = 3 * z ^ 2 ∧ x ^ 3 - 1 = d ^ 3 * u ^ 2 := by
  intro h
  obtain ⟨e, k, he, _, hsq, hes, hk, _, hleast, _, hx, hdiv, _⟩ :=
    (pell_test_iff hd hCohn hBW).mp h
  have h2 : 2 < e := by
    by_contra! hc
    have he2 : e = 2 := by omega
    have h2' : e ∣ pellC 1 := by rw [he2]; exact dvd_refl 2
    have := hleast.2.2 1 (by decide) h2'
    omega
  obtain ⟨m, hm, hbad⟩ := multiplier_obstruction h2 ⟨he, d, hd, hl, hs, hes⟩
  exact hbad (cube_divides he hsq (hes.trans support_dvd) hk hleast hx hdiv hm)

end Erdos366.PellCheck
