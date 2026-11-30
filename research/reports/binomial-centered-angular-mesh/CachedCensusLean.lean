
namespace AgrawalIV1
open BigOperators

/-- Prefix sums stored largest index first. The recurrence performs
one extra addition, so each log-factorial is computed only once. -/
def reverseFactorialPrefix (f : ℕ → ℤ) : ℕ → List ℤ
  | 0 => [0]
  | n+1 =>
    let a := reverseFactorialPrefix f n
    (a.headD 0 + f (n+1)) :: a

theorem reverseFactorialPrefix_head (f : ℕ → ℤ) (n : ℕ) :
    (reverseFactorialPrefix f n).headD 0 = logFactorialScaled f n := by
  induction n with
  | zero => simp [reverseFactorialPrefix,logFactorialScaled]
  | succ n ih =>
    simp only [reverseFactorialPrefix,List.headD_cons,ih,logFactorialScaled,
      Finset.sum_range_succ]

theorem reverseFactorialPrefix_get (f : ℕ → ℤ) (n k : ℕ) (hk : k ≤ n) :
    (reverseFactorialPrefix f n)[n-k]? = some (logFactorialScaled f k) := by
  induction n with
  | zero =>
    have hz : k=0 := by omega
    subst k
    simp [reverseFactorialPrefix,logFactorialScaled]
  | succ n ih =>
    by_cases hz : k=n+1
    · subst k
      rw [Nat.sub_self,reverseFactorialPrefix]
      change some ((reverseFactorialPrefix f n).headD 0 + f (n+1)) = _
      rw [reverseFactorialPrefix_head]
      unfold logFactorialScaled
      rw [Finset.sum_range_succ]
    · have hkn : k≤n := by omega
      rw [show n+1-k=(n-k)+1 by omega,reverseFactorialPrefix,List.getElem?_cons_succ]
      exact ih hkn

/-- Cache the exact prefix values in a random-access array. -/
def factorialCache (f : ℕ → ℤ) (n : ℕ) : Array ℤ :=
  (reverseFactorialPrefix f n).toArray

def factorialLookup (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ((factorialCache f n)[n-k]?).getD 0

theorem factorialLookup_eq (f : ℕ → ℤ) (n k : ℕ) (hk : k≤n) :
    factorialLookup f n k = logFactorialScaled f k := by
  unfold factorialLookup factorialCache
  rw [List.getElem?_toArray,reverseFactorialPrefix_get f n k hk]
  rfl

def modeLogCached (lo hi : ℕ → ℤ) (N k l : ℕ) : ℤ :=
  factorialLookup hi N (k+l) - factorialLookup lo N k - factorialLookup lo N l +
    k*hi k + l*hi l - (k+l:ℕ)*lo (k+l)

theorem modeLogCached_eq (lo hi : ℕ → ℤ) (N k l : ℕ) (h : k+l≤N) :
    modeLogCached lo hi N k l = modeLogUpper lo hi k l := by
  unfold modeLogCached modeLogUpper
  rw [factorialLookup_eq _ _ _ h, factorialLookup_eq _ _ _ (by omega),
    factorialLookup_eq _ _ _ (by omega)]

theorem modeLogCached_sound (lo hi : ℕ → ℤ) (N : ℕ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (h : k+l≤N)
    (hlo : ∀ j : ℕ, 0 < j → (lo j:ℝ) ≤ (2:ℝ)^40*Real.log (j:ℝ))
    (hhi : ∀ j : ℕ, 0 < j → (2:ℝ)^40*Real.log (j:ℝ) ≤ (hi j:ℝ)) :
    (2:ℝ)^40*Real.log (selfMode k l) ≤ (modeLogCached lo hi N k l:ℝ) := by
  rw [modeLogCached_eq _ _ _ _ _ h]
  exact modeLogUpper_sound lo hi hk hl hlo hhi

#print axioms factorialLookup_eq
#print axioms modeLogCached_sound
end AgrawalIV1


namespace AgrawalIV1
open BigOperators

def tableLookup (A : Array ℕ) (k : ℕ) : ℕ := (A[k]?).getD 0

private theorem tableLookup_ofFn {n k : ℕ} (f : ℕ → ℕ) (hk : k<n) :
    tableLookup (Array.ofFn (n:=n) (fun i ↦ f i.val)) k = f k := by
  unfold tableLookup
  rw [Array.getElem?_ofFn]
  simp [hk]

/-- The two intensity log pairs can be evaluated once, not once per k. -/
def preparedCoarseDev (i j : ℕ) : ℕ → ℕ :=
  let N := blockHi i
  let l := coarseLoNumerator j
  let u := coarseHiNumerator i j
  let lp := (logRatScaled l 1024).2
  let lq := (logRatScaled (N*1024-l) 1024).2
  let up := (logRatScaled u 1024).2
  let uq := (logRatScaled (N*1024-u) 1024).2
  fun k ↦ if 1024*k < l then devLowerAt censusLogLo N k lp lq else
    if u < 1024*k then devLowerAt censusLogLo N k up uq else 0

theorem preparedCoarseDev_eq (i j k : ℕ) :
    preparedCoarseDev i j k = coarseCellDev i j k := rfl

def preparedModeMass (lo hi : ℕ → ℤ) (N : ℕ) : ℕ → ℕ :=
  let fL := factorialCache lo N
  let fH := factorialCache hi N
  fun k ↦
    if k=0 ∨ N≤k then 2^40 else
      let l := N-k
      let u := (fH[0]?).getD 0 - (fL[N-k]?).getD 0 - (fL[N-l]?).getD 0 +
        (k:ℤ)*hi k + (l:ℤ)*hi l - (N:ℤ)*lo N
      if 0≤u then 2^40 else expFast40 (modeIndex u)

theorem preparedModeMass_eq (lo hi : ℕ → ℤ) (N k : ℕ) :
    preparedModeMass lo hi N k = modeMassFast lo hi N k := by
  by_cases h : k=0 ∨ N≤k
  · simp [preparedModeMass,modeMassFast,h]
  have hkn : k≤N := by omega
  have hl : N-k≤N := Nat.sub_le _ _
  have hkl : k+(N-k)=N := Nat.add_sub_of_le hkn
  have hh : ((factorialCache hi N)[0]?).getD 0 = logFactorialScaled hi N := by
    simpa only [factorialLookup,Nat.sub_self] using factorialLookup_eq hi N N le_rfl
  have hk : ((factorialCache lo N)[N-k]?).getD 0 = logFactorialScaled lo k :=
    factorialLookup_eq lo N k hkn
  have hl' : ((factorialCache lo N)[N-(N-k)]?).getD 0 = logFactorialScaled lo (N-k) :=
    factorialLookup_eq lo N (N-k) hl
  simp [preparedModeMass,modeMassFast,h,hh,hk,hl',modeLogUpper,hkl]

def coarseMassCache (i : ℕ) : Array ℕ :=
  let f := preparedModeMass censusLogLo censusLogHi (blockLo i)
  Array.ofFn (n:=min (blockHi i) 1599+1) (fun k ↦ f k.val)

def coarseDevCache (i j : ℕ) : Array ℕ :=
  let f := preparedCoarseDev i j
  Array.ofFn (n:=min (blockHi i) 1599+1) (fun k ↦ f k.val)

private theorem coarseMassCache_eq (i k : ℕ) (hk : k < min (blockHi i) 1599+1) :
    tableLookup (coarseMassCache i) k = fastCellMass i k := by
  rw [coarseMassCache,tableLookup_ofFn _ hk,preparedModeMass_eq]
  rfl

private theorem coarseDevCache_eq (i j k : ℕ) (hk : k < min (blockHi i) 1599+1) :
    tableLookup (coarseDevCache i j) k = coarseCellDev i j k := by
  rw [coarseDevCache,tableLookup_ofFn _ hk,preparedCoarseDev_eq]

/-- Shared fixed-point exponential lookup for all indices used by any row. -/
def coarseExpCache : Array ℕ :=
  Array.ofFn (n:=32769) (fun j ↦ expFast40 j.val)

theorem coarseExpCache_eq (j : ℕ) (hj : j ≤ 32768) :
    tableLookup coarseExpCache j = expFast40 j :=
  tableLookup_ofFn expFast40 (by omega : j<32769)

def cachedRowNumerator (N r : ℕ) (M D E : Array ℕ) : ℕ :=
  (∑ k ∈ Finset.range (min N 1599+1),
    tableLookup M k * tableLookup E (devExpIndex (rateScaled r) (tableLookup D k))) + 65536

/-- A production evaluator may share the mass table across a block,
the deviance table across its three rates, and the exponential table
globally. The cached implementation is exactly the verified row. -/
theorem cachedRow_eq (i j r : ℕ) :
    cachedRowNumerator (blockHi i) r (coarseMassCache i) (coarseDevCache i j) coarseExpCache =
      coarseSecantRow i j r := by
  unfold cachedRowNumerator coarseSecantRow rowFastNumerator
  apply congrArg (fun x : ℕ ↦ x + 65536)
  apply Finset.sum_congr rfl
  intro k hk
  rw [coarseMassCache_eq i k (Finset.mem_range.mp hk),coarseDevCache_eq i j k (Finset.mem_range.mp hk)]
  rw [coarseExpCache_eq _ (show devExpIndex _ _ ≤ 32768 from min_le_left _ _)]

#print axioms cachedRow_eq
end AgrawalIV1


namespace AgrawalIV1

def CoarseBlockOK (i : ℕ) : Prop :=
  ∀ j : Fin (Nat.sqrt (coarseIntensityCap i-1)+1),
    let J := j.val+1
    (coarseSecantRow i J 10:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10) ∧
    (coarseSecantRow i J 32:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
      (tangentNumerator (29/32) (rateScaled 32)) ∧
    (coarseSecantRow i J 56:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56)

instance (i : ℕ) : Decidable (CoarseBlockOK i) := by unfold CoarseBlockOK; infer_instance

theorem coarseGuard_of_all_blocks (h : ∀ i : Fin 210, CoarseBlockOK i.val) :
    CoarseSecantGuard (39/64) (29/32) := by
  intro i hi j hj _ hcap
  have hJ : j-1 ≤ Nat.sqrt (coarseIntensityCap i-1) := by
    apply Nat.le_sqrt.2
    rw [← pow_two]
    omega
  let jj : Fin (Nat.sqrt (coarseIntensityCap i-1)+1) := ⟨j-1,by omega⟩
  have hh := h ⟨i,hi⟩ jj
  dsimp only [jj] at hh
  rwa [Nat.sub_add_cancel (by omega : 1≤j)] at hh

end AgrawalIV1


namespace AgrawalIV1
open BigOperators

/-- A Boolean checker whose compiled computation explicitly shares
tables across rows and rates. The exponential table is built once. -/
def checkCachedBlock (E : Array ℕ) (i : ℕ) : Bool :=
  let M := coarseMassCache i
  let N := blockHi i
  (List.range (Nat.sqrt (coarseIntensityCap i-1)+1)).all fun k ↦
    let D := coarseDevCache i (k+1)
    decide (
      (cachedRowNumerator N 10 M D E:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10) ∧
      (cachedRowNumerator N 32 M D E:ℤ) ≤ min
        (tangentNumerator (39/64) (rateScaled 32)) (tangentNumerator (29/32) (rateScaled 32)) ∧
      (cachedRowNumerator N 56 M D E:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56))

theorem checkCachedBlock_sound (i : ℕ) (h : checkCachedBlock coarseExpCache i = true) :
    CoarseBlockOK i := by
  intro j
  unfold checkCachedBlock at h
  have hh := (List.all_eq_true.mp h) j.val (List.mem_range.mpr j.isLt)
  simp only [decide_eq_true_eq,cachedRow_eq] at hh
  exact hh

def checkCachedCensus : Bool :=
  let E := coarseExpCache
  (List.range 210).all (checkCachedBlock E)

theorem coarseGuard_of_cached_check (h : checkCachedCensus = true) :
    CoarseSecantGuard (39/64) (29/32) := by
  apply coarseGuard_of_all_blocks
  intro i
  apply checkCachedBlock_sound i.val
  unfold checkCachedCensus at h
  exact (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)

#print axioms coarseGuard_of_cached_check
end AgrawalIV1
