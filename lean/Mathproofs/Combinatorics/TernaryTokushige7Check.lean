import Mathproofs.Combinatorics.TernaryTokushigeBlocks

/-!
# Tokushige's problem for k = 7: what a shape certificate proves

For `k = 7` (`n = 22`) the first three centres `u₀, u₁, u₂` give a nine-type profile
(`TokushigeProduct.profile`). Its *shape* (`shapeOf`) is the sorted list of its nonzero
entries. `TernaryPhaseBridge.balanced_prefix_all_k` chooses balanced symbol counts on every
type so that the words of the product set are good for the first three centres, and
`TokushigeProduct.exists_good_word` finds a word good for every centre once the bad words of
the centres `i = 4, …, 14` are few enough. A shape certificate (`Cert`) bounds them, for
every centre sequence of that shape, with one kernel evaluation (`certOK`).

* Banks. `bankOf s` must hold the packed distribution `distP B m h` of every balanced block
  of size `s` (`m ∈ balancedOf s`) against every centre histogram `h` of size `s`.
  `bankFacts_of_checks` gets this (`BankFacts`) from the checks `bankPartOK` of the three
  balanced orientations and the mass check `bankMassOK`. `bankPartOK_of_rows` assembles an
  orientation's check from kernel evaluations of a few rows each.
* `cert_sound`: for a profile of the certificate's shape and any balanced histograms and
  centre histograms, the convolution over the nine types has the certificate's mass and
  window bounds. The blocks are matched to the banks by sorting the types by size; empty
  types contribute the factor `[1]`.
* `statement7_of_certs`: Tokushige's statement for `n = 22` holds for every centre sequence
  whose profile has the shape of a checked certificate.
* `statement7_of_blocks`: the same for a coalescing of the nine types into blocks
  (`TokushigeBlocks`): if the block sizes have the shape of a checked certificate and the
  balanced block counts `balVec` with phases `φ` satisfy the bands of the first three
  centres (`TokushigeBlocks.FirstBands`), a good word exists.

The banks and certificates are generated data (`TernaryTokushige7Banks`,
`TernaryTokushige7Shapes*`); this module does not depend on them.
-/

namespace Tokushige7
open TernaryCover TernaryContingency TernaryNumericRows PackedConv BlockDist BlockProduct
open PackedWindows TokushigeProblem TokushigeProduct OneCenterBudget TokushigeBlocks

/-- The packing base. Every mass of the k = 7 check is below `3 ^ 22 < 2 ^ 35`. -/
def B : Nat := 2 ^ 36

/-- The largest block size with a bank: `22 = n`, so every block of a profile has one. -/
def maxPart : Nat := 22

/-! ## Base windows -/

/-- The base windows of the centres `i = r + 4`, `r < 11`: a word is bad for centre `i` when
its agreements with it are fewer than `k + 1 - i` or at least `k + i + 1`, for `k = 7`. -/
def W0 : List (Nat × Nat) := (List.range 11).map fun r => (7 + 1 - (r + 4), 7 + (r + 4) + 1)

theorem W0_length : W0.length = 11 := by simp [W0]

theorem W0_getElem (r : Nat) (hr : r < W0.length) :
    W0[r] = (7 + 1 - (r + 4), 7 + (r + 4) + 1) := by
  simp [W0]

/-! ## Balanced blocks and banks -/

/-- The balanced symbol counts with total `s`: one orientation if `3 ∣ s`, three otherwise. -/
def balancedOf (s : Nat) : List ColorCounts :=
  if s % 3 = 0 then [(s / 3, s / 3, s / 3)]
  else if s % 3 = 1 then
    [(s / 3 + 1, s / 3, s / 3), (s / 3, s / 3 + 1, s / 3), (s / 3, s / 3, s / 3 + 1)]
  else [(s / 3 + 1, s / 3 + 1, s / 3), (s / 3 + 1, s / 3, s / 3 + 1), (s / 3, s / 3 + 1, s / 3 + 1)]

theorem mem_balancedOf {x y z : Nat} (hxy : x ≤ y + 1) (hyx : y ≤ x + 1) (hxz : x ≤ z + 1)
    (hzx : z ≤ x + 1) (hyz : y ≤ z + 1) (hzy : z ≤ y + 1) :
    (x, y, z) ∈ balancedOf (x + y + z) := by
  unfold balancedOf
  split
  · simp only [List.mem_singleton, Prod.mk.injEq]
    omega
  · split
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega

theorem total_of_mem_balancedOf {s : Nat} {m : ColorCounts} (h : m ∈ balancedOf s) :
    m.1 + m.2.1 + m.2.2 = s := by
  unfold balancedOf at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h
    dsimp only
    omega
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> dsimp only <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> dsimp only <;> omega

theorem balancedOf_length (s : Nat) : (balancedOf s).length ≤ 3 := by
  unfold balancedOf
  split
  · simp
  · split <;> simp

theorem balancedOf_zero : balancedOf 0 = [(0, 0, 0)] := rfl

theorem balVec_mem (p φ : Nat) : balVec p φ ∈ balancedOf p := by
  have hp : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hφ : φ % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold balVec bal balancedOf
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h <;>
    rcases (show φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2 by omega) with g | g | g <;>
    simp [h, g]

/-- The number of words of a balanced block of size `s`. -/
def tauOf (s : Nat) : Nat :=
  TernaryMultinomial.multinomial s (s / 3) ((s + 1) / 3) ((s + 2) / 3)

/-- Kernel check: the bank of size `s` holds the packed distribution of the `i`-th balanced
orientation against every centre histogram of size `s`. -/
def bankPartOK (bankOf : Nat → List Nat) (s i : Nat) : Bool :=
  match (balancedOf s)[i]? with
  | some m => (List.range (s + 1)).all (bankRowOK B m (bankOf s))
  | none => true

/-- `bankPartOK` from its rows `0, …, s`, checked in shards (`BlockDist.bankRowsUpTo_shard`):
one kernel evaluation's memory grows with its length, so the large banks are checked a few
rows at a time. -/
theorem bankPartOK_of_rows {bankOf : Nat → List Nat} {s i : Nat} {m : ColorCounts}
    (hm : (balancedOf s)[i]? = some m) (hrows : BankRowsUpTo B m (bankOf s) (s + 1)) :
    bankPartOK bankOf s i = true := by
  simp only [bankPartOK, hm, List.all_eq_true, List.mem_range]
  exact hrows

/-- Kernel check of the masses: `tauOf s` is positive and the number of words of every
balanced orientation, and every bank element packs `s + 1` digits of total `tauOf s`. -/
def bankMassOK (bankOf : Nat → List Nat) (s : Nat) : Bool :=
  decide (1 ≤ tauOf s) &&
    (balancedOf s).all (fun m =>
      decide (TernaryMultinomial.multinomial s m.1 m.2.1 m.2.2 = tauOf s)) &&
    (bankOf s).all (validOK B (tauOf s) (s + 1))

/-- What the bank checks of size `s` give. -/
structure BankFacts (bankOf : Nat → List Nat) (s : Nat) : Prop where
  mem : ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, distP B m h ∈ bankOf s
  valid : ∀ q ∈ bankOf s, ValidLen B (tauOf s) (s + 1) q
  mass : ∀ m ∈ balancedOf s, TernaryMultinomial.multinomial s m.1 m.2.1 m.2.2 = tauOf s
  pos : 1 ≤ tauOf s

theorem bankFacts_of_checks (bankOf : Nat → List Nat) (s : Nat)
    (h0 : bankPartOK bankOf s 0 = true) (h1 : bankPartOK bankOf s 1 = true)
    (h2 : bankPartOK bankOf s 2 = true) (hm : bankMassOK bankOf s = true) :
    BankFacts bankOf s := by
  simp only [bankMassOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  obtain ⟨⟨hpos, hmass⟩, hvalid⟩ := hm
  refine ⟨?_, fun q hq => validLen_of_validOK (hvalid q hq), hmass, hpos⟩
  intro m hm h hh
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hi3 : i < 3 := Nat.lt_of_lt_of_le hi (balancedOf_length s)
  have hpart : bankPartOK bankOf s i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
  have hget' : (balancedOf s)[i]? = some m := by
    rw [List.getElem?_eq_getElem hi, hget]
  simp only [bankPartOK, hget', List.all_eq_true, List.mem_range] at hpart
  have htot := total_of_mem_balancedOf hm
  have hrows : BankRowsUpTo B m (bankOf s) (m.1 + m.2.1 + m.2.2 + 1) := by
    intro a ha
    exact hpart a (by omega)
  have hval : (bankOf s).all (validOK B (tauOf s) (m.1 + m.2.1 + m.2.2 + 1)) = true := by
    rw [htot, List.all_eq_true]
    exact hvalid
  exact (bankFor_of_rows hrows hval).1 h (by rw [htot]; exact hh)

/-! ## Certificates -/

/-- A certificate for one shape: the sorted block sizes, the block order (`desc`: reversed),
the pruning steps of `PackedWindows.runW` and bounds for the eleven base windows. -/
structure Cert where
  shape : List Nat
  desc : Bool
  steps : List Step
  bounds : List Nat

/-- The block sizes in the order of multiplication. -/
def Cert.order (c : Cert) : List Nat := if c.desc then c.shape.reverse else c.shape

/-- The size of the product set. -/
def Cert.mass (c : Cert) : Nat := (c.order.map tauOf).prod

/-- The banks, in the order of multiplication. -/
def Cert.banks (bankOf : Nat → List Nat) (c : Cert) : List (Nat × List Nat) :=
  c.order.map fun s => (s, bankOf s)

/-- **The kernel check of a certificate.** -/
def certOK (bankOf : Nat → List Nat) (c : Cert) : Bool :=
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ maxPart)) && decide (c.bounds.length = 11) &&
    decide (c.mass < B - 1) && decide (3 * c.bounds.sum < c.mass) &&
    windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds)

theorem certOK_facts {bankOf : Nat → List Nat} {c : Cert} (hc : certOK bankOf c = true) :
    (∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ maxPart) ∧ c.bounds.length = 11 ∧ c.mass < B - 1 ∧
      3 * c.bounds.sum < c.mass ∧
      windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds) = true := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  exact ⟨h1, h2, h3, h4, h5⟩

theorem mem_order {c : Cert} {s : Nat} (h : s ∈ c.order) : s ∈ c.shape := by
  unfold Cert.order at h
  split at h
  · exact List.mem_reverse.mp h
  · exact h

/-! ## Shapes of profiles -/

/-- Insert the type `t` before the first type of larger or equal count. -/
def insertBy (n : Fin 9 → Nat) (t : Fin 9) : List (Fin 9) → List (Fin 9)
  | [] => [t]
  | s :: ss => if n t ≤ n s then t :: s :: ss else s :: insertBy n t ss

/-- The types of nonzero count, sorted by count. Insertion sort is structurally recursive, so
the kernel can evaluate the shape of a concrete profile. -/
def typeOrder (n : Fin 9 → Nat) : List (Fin 9) :=
  ((List.finRange 9).filter fun t => n t != 0).foldr (insertBy n) []

/-- The shape of a profile: its nonzero counts in increasing order. -/
def shapeOf (n : Fin 9 → Nat) : List Nat := (typeOrder n).map n

theorem insertBy_perm (n : Fin 9 → Nat) (t : Fin 9) :
    ∀ l : List (Fin 9), (insertBy n t l).Perm (t :: l)
  | [] => List.Perm.refl _
  | s :: ss => by
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact ((insertBy_perm n t ss).cons s).trans (List.Perm.swap t s ss)

theorem foldr_insertBy_perm (n : Fin 9 → Nat) :
    ∀ l : List (Fin 9), (l.foldr (insertBy n) []).Perm l
  | [] => List.Perm.refl _
  | t :: l => by
    rw [List.foldr_cons]
    exact (insertBy_perm n t _).trans ((foldr_insertBy_perm n l).cons t)

theorem typeOrder_perm (n : Fin 9 → Nat) :
    (typeOrder n).Perm ((List.finRange 9).filter fun t => n t != 0) :=
  foldr_insertBy_perm n _

/-! ## Products over the nine types -/

theorem convNest_ones : ∀ Bs : List (List Nat), (∀ D ∈ Bs, D = [1]) → convNest Bs = [1]
  | [], _ => rfl
  | D :: Bs, h => by
    rw [convNest, h D List.mem_cons_self,
      convNest_ones Bs (fun E hE => h E (List.mem_cons_of_mem _ hE))]
    rfl

theorem convNest_append_ones : ∀ (As Bs : List (List Nat)), (∀ D ∈ Bs, D = [1]) →
    convNest (As ++ Bs) = convNest As
  | [], Bs, h => by rw [List.nil_append, convNest_ones Bs h]; rfl
  | A :: As, Bs, h => by
    rw [List.cons_append, convNest, convNest, convNest_append_ones As Bs h]

theorem forall2_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ l : List α, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => Forall2.nil
  | x :: l, h => Forall2.cons (h x List.mem_cons_self)
      (forall2_map l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem winVal_congr {D E : List Nat} (h : ∀ t, tail t D = tail t E) (a b : Nat) :
    winVal a b D = winVal a b E := by
  unfold winVal
  rw [← tail_zero D, ← tail_zero E, h 0, h a, h b]

/-- **The window bounds of a certificate**, for nine block distributions `f t` of a profile
`n` of the certificate's shape: empty types carry `[1]`, the others an element of their
bank of the right mass. -/
theorem cert_windows {bankOf : Nat → List Nat} {c : Cert} (hc : certOK bankOf c = true)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (f : Fin 9 → List Nat)
    (hzero : ∀ t, n t = 0 → f t = [1])
    (hbank : ∀ t, n t ≠ 0 → enc B (f t) ∈ bankOf (n t))
    (hmass : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t)) :
    (convNest ((List.finRange 9).map f)).sum = c.mass ∧
      ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map f)) ≤ c.bounds.getD r 0 := by
  obtain ⟨hsizes, hlen, hprod, -, hok⟩ := certOK_facts hc
  have hfacts : ∀ s ∈ c.order, BankFacts bankOf s := fun s hs =>
    hbanks s (hsizes s (mem_order hs)).1 (hsizes s (mem_order hs)).2
  -- the order of multiplication, as a list of types
  let ord := if c.desc then (typeOrder n).reverse else typeOrder n
  have hord : c.order = ord.map n := by
    simp only [Cert.order, ord, ← hshape, shapeOf]
    split <;> simp [List.map_reverse]
  have hperm1 : ord.Perm ((List.finRange 9).filter fun t => n t != 0) := by
    have : ord.Perm (typeOrder n) := by
      simp only [ord]
      split
      · exact List.reverse_perm _
      · exact List.Perm.refl _
    exact this.trans (typeOrder_perm n)
  have hne : ∀ t ∈ ord, n t ≠ 0 := by
    intro t ht
    have := (hperm1.mem_iff).mp ht
    simpa using this
  -- the empty types
  let zs := (List.finRange 9).filter fun t => !(n t != 0)
  have hzs : ∀ D ∈ zs.map f, D = [1] := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hD
    exact hzero t (by simpa [zs] using ht)
  have hperm : ((List.finRange 9).map f).Perm (ord.map f ++ zs.map f) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have htail : ∀ x, tail x (convNest ((List.finRange 9).map f)) = tail x (convNest (ord.map f)) := by
    intro x
    rw [tail_convNest_perm hperm, convNest_append_ones _ _ hzs]
  -- the kernel check
  have hv : Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) (c.banks bankOf)
      (c.order.map tauOf) :=
    forall2_map (f := fun s => (s, bankOf s)) (g := tauOf) c.order fun s hs =>
      (hfacts s hs).valid
  have hpos : ∀ τ ∈ c.order.map tauOf, 1 ≤ τ := by
    intro τ hτ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hτ
    exact (hfacts s hs).pos
  have hDs : Forall2 (fun D b => enc B D ∈ b) (ord.map f) ((c.banks bankOf).map Prod.snd) := by
    have e : (c.banks bankOf).map Prod.snd = ord.map fun t => bankOf (n t) := by
      simp only [Cert.banks, List.map_map, hord]
      rfl
    rw [e]
    exact forall2_map ord fun t ht => hbank t (hne t ht)
  have hsum : (convNest (ord.map f)).sum = (c.order.map tauOf).prod := by
    rw [sum_convNest, hord, List.map_map, List.map_map]
    congr 1
    exact map_congr_mem fun t ht => hmass t (hne t ht)
  have hwin := winVal_le_of_windowsOK (τs := c.order.map tauOf) (by decide) (closed_condsOf W0)
    hv hpos hprod hok hDs hsum
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← tail_zero, htail 0, tail_zero, hsum]
    rfl
  · have hr1 : r < (W0.zip c.bounds).length := by simp [W0_length, hlen, hr]
    have hw := hwin _ (List.getElem_mem hr1)
    rw [List.getElem_zip, W0_getElem r (by rw [W0_length]; exact hr)] at hw
    rw [winVal_congr htail]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < c.bounds.length by omega)]
      using hw

/-- **What a certificate proves**, for balanced block histograms `m` and centre histograms
`h` of a profile `n` of the certificate's shape. -/
theorem cert_sound {bankOf : Nat → List Nat} {c : Cert} (hc : certOK bankOf c = true)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t)) :
    (convNest ((List.finRange 9).map fun t => distL (m t) (h t))).sum = c.mass ∧
      ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map fun t => distL (m t) (h t))) ≤ c.bounds.getD r 0 := by
  obtain ⟨hsizes, -, -, -, -⟩ := certOK_facts hc
  -- the sizes of the nonempty types are parts of the shape
  have hpart : ∀ t, n t ≠ 0 → BankFacts bankOf (n t) := by
    intro t ht
    have hmem : n t ∈ c.shape := by
      rw [← hshape, shapeOf]
      refine List.mem_map.mpr ⟨t, ?_, rfl⟩
      exact (typeOrder_perm n).mem_iff.mpr (by simpa using ht)
    exact hbanks _ (hsizes _ hmem).1 (hsizes _ hmem).2
  refine cert_windows hc hbanks n hshape _ (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · have hmt := hm t
    have hht := hh t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hh' : h t with ⟨a, b, d⟩
    rw [hh', ht, mem_simplex] at hht
    rw [hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  · rw [← distP_eq]
    exact (hpart t ht).mem (m t) (hm t) (h t) (hh t)
  · rcases hh' : h t with ⟨a, b, d⟩
    have hht := hh t
    rw [hh', mem_simplex] at hht
    rw [distL_sum]
    simp only
    rw [hht]
    exact (hpart t ht).mass (m t) (hm t)

/-! ## Tokushige's statement for accepted shapes -/

theorem histC_mem (hist : BalancedNine.Histogram) (n : Fin 9 → Nat)
    (htot : ∀ t, BalancedNine.total (hist t) = n t) (hbal : ∀ t p p', hist t p ≤ hist t p' + 1)
    (t : Fin 9) : histC hist t ∈ balancedOf (n t) := by
  have h3 : BalancedNine.total (hist t) = hist t 0 + hist t 1 + hist t 2 := by
    simp only [BalancedNine.total_succ, BalancedNine.total_zero]
    show hist t 0 + (hist t 1 + (hist t 2 + 0)) = _
    omega
  rw [← htot t, h3]
  exact mem_balancedOf (hbal t 0 1) (hbal t 1 0) (hbal t 0 2) (hbal t 2 0) (hbal t 1 2)
    (hbal t 2 1)

/-- **Tokushige's statement for `n = 22`, for the shapes of checked certificates.** -/
theorem statement7_of_certs (bankOf : Nat → List Nat)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s)
    (certs : List Cert) (hcerts : ∀ c ∈ certs, certOK bankOf c = true)
    (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22)
    (hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ certs.map Cert.shape) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_map.mp hacc
  have hok := hcerts c hc
  obtain ⟨-, hlen, -, h3, -⟩ := certOK_facts hok
  have hl : ∀ j, (ctrOf u (u 0) j).length = 3 * 7 + 1 := ctrOf_length u (u 0) hu (hu 0)
  have hv : ∀ j, (vOf (ctrOf u (u 0)) j).length = 22 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  let v2 := vOf (ctrOf u (u 0)) 1
  let v3 := vOf (ctrOf u (u 0)) 2
  have hn : profile (u 0) (u 1) (u 2) = fun t => (typesOf v2 v3).count t := rfl
  have hN : BalancedNine.N (profile (u 0) (u 1) (u 2)) = 3 * 7 + 1 := by
    rw [profile_total _ _ _ (by rw [hu, hu]) (by rw [hu, hu]), hu]
  obtain ⟨hist, htot, hbal, hbands⟩ := TernaryPhaseBridge.balanced_prefix_all_k _ 7 hN
  have hm := histC_mem hist _ htot hbal
  rw [hn] at hm hcs
  have hsound : ∀ e : Word, e.length = 22 →
      (distOf v2 v3 (histC hist) e).sum = c.mass ∧
        ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1) (distOf v2 v3 (histC hist) e) ≤
          c.bounds.getD r 0 := fun e he =>
    cert_sound hok hbanks _ hcs.symm (histC hist) _ hm
      (wordCounts_esub_mem v2 v3 e (by rw [hv, hv]) (by rw [hv, he]))
  obtain ⟨w, hw, hg⟩ := exists_good_word 7 (ctrOf u (u 0)) hl hist hbands c.bounds
    (by omega) (fun r hr d => (hsound _ (by rw [shiftWord, List.length_map, hv])).2 r (by omega))
    (by rw [(hsound v2 (hv 1)).1]; exact h3)
  exact ⟨w, hw, statement_witness 7 u hu w hw hg⟩

/-- **Tokushige's statement for `n = 22`, for a coalescing of the types into blocks.** If the
block sizes of `β` have the shape of a checked certificate and the balanced block counts with
phases `φ` satisfy the bands of the first three centres, a good word exists. -/
theorem statement7_of_blocks (bankOf : Nat → List Nat)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s)
    (certs : List Cert) (hcerts : ∀ c ∈ certs, certOK bankOf c = true)
    (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22) (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hacc : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) β) ∈ certs.map Cert.shape)
    (hband : FirstBands 7 (profile (u 0) (u 1) (u 2)) β
      (fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b))) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_map.mp hacc
  have hok := hcerts c hc
  obtain ⟨-, hlen, -, h3, -⟩ := certOK_facts hok
  have hl : ∀ j, (ctrOf u (u 0) j).length = 3 * 7 + 1 := ctrOf_length u (u 0) hu (hu 0)
  have hv : ∀ j, (vOf (ctrOf u (u 0)) j).length = 22 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  let v2 := vOf (ctrOf u (u 0)) 1
  let v3 := vOf (ctrOf u (u 0)) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hn : profile (u 0) (u 1) (u 2) = fun t => (typesOf v2 v3).count t := rfl
  let m : Fin 9 → ColorCounts := fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf (blockSize (profile (u 0) (u 1) (u 2)) β b) := fun b =>
    balVec_mem _ _
  rw [hn] at hm hcs
  have hsound : ∀ e : Word, e.length = 22 →
      (distCols m (blockCols β (cols v2 v3 e))).sum = c.mass ∧
        ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
          (distCols m (blockCols β (cols v2 v3 e))) ≤ c.bounds.getD r 0 := fun e he =>
    cert_sound hok hbanks _ hcs.symm m _ hm
      (wordCounts_esub_blocks_mem β v2 v3 e h1 (by rw [hv, he]))
  obtain ⟨w, hw, hg⟩ := exists_good_word_blocks 7 (ctrOf u (u 0)) hl β m hband c.bounds
    (by omega) (fun r hr d => (hsound _ (by rw [shiftWord_length, hv])).2 r (by omega))
    (by rw [(hsound v2 (hv 1)).1]; exact h3)
  exact ⟨w, hw, statement_witness 7 u hu w hw hg⟩

end Tokushige7

#print axioms Tokushige7.bankPartOK_of_rows
#print axioms Tokushige7.bankFacts_of_checks
#print axioms Tokushige7.cert_windows
#print axioms Tokushige7.cert_sound
#print axioms Tokushige7.statement7_of_certs
#print axioms Tokushige7.balVec_mem
#print axioms Tokushige7.statement7_of_blocks
