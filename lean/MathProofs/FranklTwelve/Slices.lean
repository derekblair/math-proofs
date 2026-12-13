import MathProofs.FranklHeightSix.Published.FranklElevenB
import Mathlib.Data.Fintype.EquivFin

/-!
# Weighted slices on twelve points

Vučković and Živković, *The 12-Element Case of Frankl's Conjecture* (2017),
Corollary 2 and Algorithms 2–4. We omit the empty set and seek a strictly
positive total share. Some rows have a positive top slice and nonnegative remaining
slices. Other rows need a global sum. The finite checks use the proved share verifier.
-/

namespace FranklHeightSix.VZ

open Finset Poonen VaughanCert BM11Cert

variable {F : Finset (Finset ℕ)} {h : ℕ}

/-- A row of the calculation with constant weights inside and outside the support. -/
structure Row where
  m : ℕ
  inside : ℕ
  outside : ℕ
  size : ℕ → ℕ
  gens : List ℕ
  order : List ℕ

namespace Row

variable (r : Row)

/-- The integer contribution before subtraction of the total weight. -/
def value (k x : ℕ) : ℕ := 2 * (r.inside * r.size x + r.outside * k)

def total : ℕ := r.inside * r.m + r.outside * (12 - r.m)

def target (k : ℕ) : ℕ := if k = 12 - r.m then 1 else 0

def share (k : ℕ) (B : Finset ℕ) : ℤ :=
  ∑ x ∈ B, ((r.value k x : ℤ) - (r.total : ℤ))

/-- The semantic conditions on the three finite tables. -/
structure Valid : Prop where
  count : ∀ s : Finset (Fin r.m), r.size (encFin s) = s.card
  order : ∀ x < 2 ^ r.m, x ∈ r.order
  closed : ∀ x ∈ r.gens, ∀ y ∈ r.gens, Nat.lor x y ∈ r.gens

/-- An active hypercube. The last field keeps a witness in the actual family for
each code and thus permits structural exclusions in addition to size bounds. -/
structure Cube (F : Finset (Finset ℕ)) (k : ℕ) (B : Finset ℕ) : Prop where
  bound : ∀ x ∈ B, x < 2 ^ r.m
  top : 2 ^ r.m - 1 ∈ B
  unions : ∀ x ∈ B, ∀ y ∈ B, Nat.lor x y ∈ B
  stable : ∀ x ∈ B, ∀ a ∈ r.gens, Nat.lor x a ∈ B
  sizes : ∀ x ∈ B, ∃ S ∈ F, ∃ A ∈ F, S.card = r.m ∧ A.card = k + r.size x ∧
    (S ∪ A).card = k + r.m
  withGen : ∀ x ∈ B, ∀ a ∈ r.gens, ∃ D ∈ F, ∃ A ∈ F,
    D.card = r.size a ∧ A.card = k + r.size x ∧ (A ∪ D).card = k + r.size (Nat.lor x a)
  realization : ∃ f : ℕ → Finset ℕ, Set.InjOn f (B : Set ℕ) ∧
    (∀ x ∈ B, f x ∈ F ∧ (f x).card = k + r.size x) ∧
    ∀ x ∈ B, ∀ y ∈ B, f x ∪ f y = f (Nat.lor x y)

/-- Exclude codes below the minimum member size and any further impossible codes. -/
def mask (k d : ℕ) (extra : List ℕ) : ℕ :=
  forbMask (extra ++ r.order.filter fun x => Nat.blt (k + r.size x) d)

def checkFor (wt : ℕ → ℕ) (k d tp tn : ℕ) (extra forced : List ℕ) : Bool :=
  let ban := r.mask k d extra
  let neg := shNeg wt r.total
  checkSSN r.gens (shPos wt r.total) neg ((2 ^ r.m - 1) :: forced)
    ban tp tn (mkNegF neg ban r.order)

def checkAt (k d tp tn : ℕ) (extra forced : List ℕ) : Bool :=
  r.checkFor (r.value k) k d tp tn extra forced

def check (k d : ℕ) (extra : List ℕ := []) (forced : List ℕ := []) : Bool :=
  r.checkAt k d (r.target k) 0 extra forced

variable {r} {k d : ℕ} {B : Finset ℕ}

theorem Cube.lowerFor {wt : ℕ → ℕ} {tp tn : ℕ}
    (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    {extra forced : List ℕ} (test : r.checkFor wt k d tp tn extra forced = true)
    (ban : ∀ x ∈ extra, x ∉ B) (req : ∀ x ∈ forced, x ∈ B) :
    (tp : ℤ) - tn ≤ ∑ x ∈ B, ((wt x : ℤ) - (r.total : ℤ)) := by
  obtain ⟨f, -, hf, -⟩ := c.realization
  have hn : ∀ x ∈ B, (r.mask k d extra).testBit x = false := by
    intro x hx
    apply testBit_forbMask
    rintro y hy rfl
    rcases List.mem_append.mp hy with h | h
    · exact ban _ h hx
    · have hlt := Nat.blt_eq.mp (List.mem_filter.mp h).2
      have hle := hd _ (hf _ hx).1
      rw [(hf _ hx).2] at hle
      omega
  have hi : ∀ x ∈ (2 ^ r.m - 1) :: forced, x ∈ B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact c.top
    · exact req _ h
  exact sum_wt_sub_ge_of_checkSSN (m := r.m) (wt := wt) (thr := r.total)
    (init := (2 ^ r.m - 1) :: forced) (forbid := r.mask k d extra)
    (tp := tp) (tn := tn) v.closed v.order test c.bound ⟨_, c.top⟩ c.unions
    c.stable hi hn

theorem Cube.lowerAt {tp tn : ℕ} (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    {extra forced : List ℕ} (test : r.checkAt k d tp tn extra forced = true)
    (ban : ∀ x ∈ extra, x ∉ B) (req : ∀ x ∈ forced, x ∈ B) :
    (tp : ℤ) - tn ≤ r.share k B := by
  exact c.lowerFor (wt := r.value k) v hd test ban req

theorem Cube.lower (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    {extra forced : List ℕ} (test : r.check k d extra forced = true)
    (ban : ∀ x ∈ extra, x ∉ B) (req : ∀ x ∈ forced, x ∈ B) :
    (r.target k : ℤ) ≤ r.share k B := by
  simpa only [Nat.cast_zero, sub_zero] using
    c.lowerAt (tp := r.target k) (tn := 0) v hd test ban req

theorem Cube.simple (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    (test : r.check k d = true) : (r.target k : ℤ) ≤ r.share k B :=
  c.lower v hd test (by simp) (by simp)

variable (r) in
def codes (e : Fin r.m → ℕ) (F : Finset (Finset ℕ)) (K : Finset ℕ) :=
  (slice F (univ.image e) K).image fun X => encFin (pullFin e X)

theorem size_code (v : r.Valid) {e : Fin r.m → ℕ} (he : Function.Injective e)
    {X : Finset ℕ} (hX : X ⊆ univ.image e) : r.size (encFin (pullFin e X)) = X.card := by
  rw [v.count]
  have hi : (pullFin e X).image e = X := by
    ext x
    simp only [pullFin, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact h
    · intro hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hX hx)
      exact ⟨i, hx, rfl⟩
  exact (card_image_of_injective _ he).symm.trans (congrArg card hi)

theorem make_cube (v : r.Valid) {e : Fin r.m → ℕ} (he : Function.Injective e)
    (hcl : UnionClosed F) (hS : univ.image e ∈ F)
    (ht : encFin (univ : Finset (Fin r.m)) = 2 ^ r.m - 1)
    (hg : ∀ a ∈ r.gens, ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a)
    {K : Finset ℕ} (hK : K ∈ F.image (· \ univ.image e)) :
    r.Cube F K.card (r.codes e F K) := by
  let S := univ.image e
  have hdis : Disjoint K S := by
    obtain ⟨A, -, rfl⟩ := mem_image.1 hK
    exact disjoint_sdiff.symm
  let code := fun X => encFin (pullFin e X)
  have hi : ∀ X ⊆ S, ∀ Y ⊆ S, code X = code Y → X = Y :=
    fun _ hx _ hy hxy => pullFin_injOn hx hy (encFin_inj hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨X, -, rfl⟩ := mem_image.1 hx
    exact encFin_lt _
  · obtain ⟨X, hx⟩ := slice_nonempty hK
    have hxs := mem_powerset.1 (slice_subset_powerset _ _ _ hx)
    have hs := slice_closed_with hcl hS subset_rfl hx
    rw [union_eq_right.2 hxs] at hs
    exact mem_image.2 ⟨S, hs, (BM11.BM11Ctx.encFin_pullFin_image he univ).trans ht⟩
  · intro x hx y hy
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨X ∪ Y, slice_unionClosed hcl _ _ _ hX _ hY,
      by rw [pullFin_union, encFin_union]⟩
  · intro x hx a ha
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
    obtain ⟨Y, hY, hy, rfl⟩ := hg _ ha
    exact mem_image.2 ⟨X ∪ Y, slice_closed_with hcl hY hy hX,
      by rw [pullFin_union, encFin_union]⟩
  · intro x hx
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
    obtain ⟨hs, hm⟩ := (BM11.mem_slice_iff_union hdis).mp hX
    have hcard : S.card = r.m := by
      unfold S
      rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
    refine ⟨S, hS, X ∪ K, hm, hcard, ?_, ?_⟩
    · rw [card_union_of_disjoint (hdis.symm.mono_left hs), size_code v he hs, add_comm]
    · rw [← union_assoc, union_eq_left.mpr hs, card_union_of_disjoint hdis.symm,
        hcard, add_comm]
  · intro x hx a ha
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
    obtain ⟨Y, hY, hy, rfl⟩ := hg _ ha
    obtain ⟨hs, hm⟩ := (BM11.mem_slice_iff_union hdis).mp hX
    refine ⟨Y, hY, X ∪ K, hm, (size_code v he hy).symm, ?_, ?_⟩
    · rw [card_union_of_disjoint (hdis.symm.mono_left hs), size_code v he hs, add_comm]
    · have sub := union_subset hs hy
      rw [union_right_comm, card_union_of_disjoint (hdis.symm.mono_left sub), ← encFin_union,
        ← pullFin_union, size_code v he sub, add_comm]
  · have rep : ∀ x, ∃ X, x ∈ r.codes e F K → X ∈ slice F S K ∧ code X = x := by
      intro x
      by_cases hx : x ∈ r.codes e F K
      · obtain ⟨X, hX⟩ := mem_image.1 hx
        exact ⟨X, fun _ => hX⟩
      · exact ⟨∅, fun h => (hx h).elim⟩
    choose X hX using rep
    have hs := fun x hx => (BM11.mem_slice_iff_union hdis).1 (hX x hx).1
    refine ⟨fun x => X x ∪ K, ?_, ?_, ?_⟩
    · intro x hx y hy heq
      change X x ∪ K = X y ∪ K at heq
      have hxy := congrArg (· \ K) heq
      rw [union_sdiff_cancel_right (hdis.symm.mono_left (hs x hx).1),
        union_sdiff_cancel_right (hdis.symm.mono_left (hs y hy).1)] at hxy
      exact (hX x hx).2.symm.trans ((congrArg code hxy).trans (hX y hy).2)
    · intro x hx
      refine ⟨(hs x hx).2, ?_⟩
      rw [card_union_of_disjoint (hdis.symm.mono_left (hs x hx).1),
        ← size_code v he (hs x hx).1, add_comm]
      exact congrArg (fun i => K.card + r.size i) (hX x hx).2
    · intro x hx y hy
      have hm : Nat.lor x y ∈ r.codes e F K := by
        refine mem_image.2 ⟨X x ∪ X y, slice_unionClosed hcl _ _ _ (hX x hx).1 _ (hX y hy).1, ?_⟩
        rw [pullFin_union, encFin_union]
        exact congrArg₂ Nat.lor (hX x hx).2 (hX y hy).2
      have hu : X x ∪ X y = X (Nat.lor x y) := by
        apply hi _ (union_subset (hs x hx).1 (hs y hy).1) _ (hs _ hm).1
        unfold code
        rw [pullFin_union, encFin_union]
        exact (congrArg₂ Nat.lor (hX x hx).2 (hX y hy).2).trans (hX _ hm).2.symm
      dsimp only
      rw [← hu]
      ext z
      simp only [mem_union]
      tauto

/-- The total incidence over any set of coordinates cannot exceed half of all slots. -/
private theorem incidences (hc : Counterexample h F) (S : Finset ℕ) :
    2 * ∑ A ∈ F, ((A ∩ S).card : ℤ) ≤ F.card * (S.card : ℤ) := by
  have hsum : ∑ A ∈ F, ((A ∩ S).card : ℤ) = ∑ x ∈ S, (freq F x : ℤ) := by
    calc
      _ = ∑ A ∈ F, ∑ x ∈ S, if x ∈ A then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun A _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_comm]
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]
        simp [freq]
  rw [hsum, mul_sum]
  calc
    _ ≤ ∑ _ ∈ S, (F.card : ℤ) := sum_le_sum fun x _ => by
      have := hc.noMajority x
      omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Sum any function of the outside and inside cardinalities by first
partitioning the family according to the outside trace. -/
theorem sum_codes (v : r.Valid) {e : Fin r.m → ℕ} (he : Function.Injective e)
    (F : Finset (Finset ℕ)) (g : ℕ → ℕ → ℤ) :
    ∑ A ∈ F, g (A \ univ.image e).card (A ∩ univ.image e).card =
      ∑ K ∈ F.image (· \ univ.image e), ∑ x ∈ r.codes e F K, g K.card (r.size x) := by
  let S := univ.image e
  let bases := F.image (· \ S)
  rw [← sum_fiberwise_of_maps_to (g := (· \ S)) (t := bases) fun A hA =>
    mem_image_of_mem _ hA]
  refine sum_congr rfl fun K _ => ?_
  have hI : Set.InjOn (· ∩ S) ((F.filter fun A => A \ S = K) : Set (Finset ℕ)) := by
    intro A hA D hD had
    have hout := (mem_filter.1 hA).2.trans (mem_filter.1 hD).2.symm
    ext x
    have h1 := Finset.ext_iff.mp had x
    have h2 := Finset.ext_iff.mp hout x
    simp only [mem_inter, mem_sdiff] at h1 h2
    tauto
  have hJ : Set.InjOn (fun X => encFin (pullFin e X)) (slice F S K : Set (Finset ℕ)) :=
    fun _ hx _ hy hxy => pullFin_injOn (mem_powerset.1 (slice_subset_powerset _ _ _ hx))
      (mem_powerset.1 (slice_subset_powerset _ _ _ hy)) (encFin_inj hxy)
  unfold codes
  rw [sum_image hJ]
  unfold slice
  rw [sum_image hI]
  refine sum_congr rfl fun A hA => ?_
  rw [size_code v he (inter_subset_right (s₁ := A) (s₂ := S)), (mem_filter.mp hA).2]

theorem sum_nonpos (v : r.Valid) (hc : Counterexample h F) (h12 : (ground F).card = 12)
    {e : Fin r.m → ℕ} (he : Function.Injective e) (hS : univ.image e ∈ F) :
    ∑ K ∈ F.image (· \ univ.image e), r.share K.card (r.codes e F K) ≤ 0 := by
  let S := univ.image e
  let R := ground F \ S
  have hs : S.card = r.m := by
    rw [show S = univ.image e from rfl, card_image_of_injective _ he, card_univ,
      Fintype.card_fin]
  have hr : R.card = 12 - r.m := by
    unfold R
    rw [card_sdiff, inter_eq_left.2 (subset_ground hS), h12, hs]
  let gain := fun A : Finset ℕ =>
    2 * ((r.inside : ℤ) * (A ∩ S).card + (r.outside : ℤ) * (A \ S).card) - r.total
  have hR : ∀ A ∈ F, A \ S = A ∩ R := by
    intro A hA
    ext a
    simp only [R, mem_sdiff, mem_inter]
    exact ⟨fun ha => ⟨ha.1, subset_ground hA ha.1, ha.2⟩, fun ha => ⟨ha.1, ha.2.2⟩⟩
  have hnonpos : ∑ A ∈ F, gain A ≤ 0 := by
    have hin := mul_le_mul_of_nonneg_left (incidences hc S) (Nat.cast_nonneg (α := ℤ) r.inside)
    have hout := mul_le_mul_of_nonneg_left (incidences hc R) (Nat.cast_nonneg (α := ℤ) r.outside)
    rw [hs] at hin
    rw [hr] at hout
    have hout' : ∑ A ∈ F, ((A \ S).card : ℤ) = ∑ A ∈ F, ((A ∩ R).card : ℤ) :=
      sum_congr rfl fun A hA => by rw [hR A hA]
    simp only [gain, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      total, Nat.cast_add, Nat.cast_mul, hout']
    linarith
  let g := fun k i : ℕ =>
    2 * ((r.inside : ℤ) * i + (r.outside : ℤ) * k) - r.total
  have hsum := sum_codes v he F g
  unfold share
  simp only [value, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  rw [← hsum]
  exact hnonpos

theorem exclude (v : r.Valid) (hc : Counterexample h F) (h12 : (ground F).card = 12)
    {e : Fin r.m → ℕ} (he : Function.Injective e) (hS : univ.image e ∈ F)
    (ht : encFin (univ : Finset (Fin r.m)) = 2 ^ r.m - 1)
    (hg : ∀ a ∈ r.gens, ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a)
    (tests : ∀ k ≤ 12 - r.m, ∀ B, r.Cube F k B → (r.target k : ℤ) ≤ r.share k B) :
    False := by
  let S := univ.image e
  let R := ground F \ S
  have hs : S.card = r.m := by
    rw [show S = univ.image e from rfl, card_image_of_injective _ he, card_univ,
      Fintype.card_fin]
  have hr : R.card = 12 - r.m := by
    unfold R
    rw [card_sdiff, inter_eq_left.2 (subset_ground hS), h12, hs]
  let bases := F.image (· \ S)
  have htop : R ∈ bases := mem_image.2 ⟨ground F, hc.closed.ground_mem hc.nonempty, rfl⟩
  have lb : ∀ K ∈ bases, (r.target K.card : ℤ) ≤ r.share K.card (r.codes e F K) := by
    intro K hK
    refine tests _ ?_ _ (make_cube v he hc.closed hS ht hg hK)
    rw [← hr]
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hK
    exact card_le_card (sdiff_subset_sdiff (subset_ground hA) subset_rfl)
  have hpos : 0 < ∑ K ∈ bases, r.share K.card (r.codes e F K) := by
    apply sum_pos' (fun K hK => (Nat.cast_nonneg _).trans (lb K hK))
    refine ⟨R, htop, lt_of_lt_of_le ?_ (lb _ htop)⟩
    simp [target, hr]
  exact (not_lt_of_ge (sum_nonpos v hc h12 he hS)) hpos

end Row

end FranklHeightSix.VZ
