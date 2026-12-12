import Mathproofs.Combinatorics.TernaryTokushigeJointBlocks
import Mathproofs.Combinatorics.TernaryTokushige7BankFacts

/-!
# Joint-colour certificates for Tokushige's problem

The joint distribution counts differences of colours `0` and `1` together. Consequently one
weighted sum bounds the words failing any of the three colour bands of one centre, with no
factor of three, and the eleven later centres are bounded by eleven weights of the same packed
product. A certificate for a block shape (`JointCert`) bounds these eleven weights for every
product of bank elements of that shape; the kernel checks the bounds on the leaves of shard
tasks (`JointCertChecked`). `jointCert_sound` turns a checked certificate into bounds for
every product set of that block shape, and `statement7_of_joint_cert` into Tokushige's
statement for a centre list whose coalesced types have that block shape.
-/

namespace TokushigeJointCheck

open TernaryCover TernaryContingency TernaryNumericRows PackedConv PackedCoeff BlockDist
open BlockProduct PackedWindows TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open TokushigeJoint TokushigeJointBlocks Tokushige7
open ExactPairConvolution (weighted weighted_congr)

/-- The bit width of the base `2 ^ jointW` in which the joint distributions are packed. Every
coefficient of a product is at most its mass, below `2 ^ 20`, and `11` times a mass is below
`2 ^ jointW`. -/
def jointW : Nat := 24

/-- The base of the joint packing. -/
def JB : Nat := 2 ^ jointW

theorem JB_gt : 11 < JB := by decide

/-- One bad predicate for each later centre, covering all three colours. -/
def badPredsTotal (k : Nat) (ctr : Nat → Word) (L : Nat) : List (Word → Bool) :=
  (List.range L).map fun r w => badWord k (r + 4) (vOf ctr (r + 3)) w

/-- **Existence by joint-colour counting.** The sum of the bounds has no factor of three. -/
theorem exists_good_word_total_of (k : Nat) (ctr : Nat → Word)
    (hl : ∀ j, (ctr j).length = 3 * k + 1) (P : Word → Bool)
    (hfirst : ∀ w : Word, w.length = 3 * k + 1 → P w = true → ∀ j, j < 3 → ∀ d : Digit,
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w) = true)
    (bounds : List Nat) (hlen : 2 * k ≤ bounds.length + 3)
    (hbad : ∀ r, r < bounds.length →
      count (fun w => P w && badWord k (r + 4) (vOf ctr (r + 3)) w)
        (words (3 * k + 1)) ≤ bounds.getD r 0)
    (hsum : bounds.sum < count P (words (3 * k + 1))) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j, j < 3 * k + 1 → good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  let fs := badPredsTotal k ctr bounds.length
  have hcount : count (fun w => P w && over fs w) (words (3 * k + 1)) <
      count P (words (3 * k + 1)) := by
    have hle := count_and_over_le (words (3 * k + 1)) P fs
    have hfs : (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum ≤
        bounds.sum := by
      rw [← sum_range_getD bounds]
      simp only [fs, badPredsTotal, List.map_map]
      apply sum_map_le
      intro r hr
      exact hbad r (List.mem_range.mp hr)
    calc
      count (fun w => P w && over fs w) (words (3 * k + 1)) ≤
          (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum := hle
      _ ≤ bounds.sum := hfs
      _ < count P (words (3 * k + 1)) := hsum
  obtain ⟨w', hw'mem, hP, hover⟩ := exists_of_count_lt P (over fs) _ hcount
  have hw' : w'.length = 3 * k + 1 := (mem_words_iff_length w' _).mp hw'mem
  refine ⟨restoreWord (ctr 0) w', by rw [restore_length _ _ ((hl 0).trans hw'.symm), hl], ?_⟩
  intro j hj
  rw [differences_restore (ctr 0) (ctr j) w' ((hl 0).trans (hl j).symm) ((hl 0).trans hw'.symm)]
  have hvj : (vOf ctr j).length = w'.length := (hv j).trans hw'.symm
  suffices hd : ∀ d : Digit,
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w') = true by
    rw [show differenceWord (ctr 0) (ctr j) = vOf ctr j from rfl]
    unfold good wordCounts
    rw [tally_differenceWord .a _ _ hvj, tally_differenceWord .b _ _ hvj,
      tally_differenceWord .c _ _ hvj, hd .a, hd .b, hd .c]
    rfl
  intro d
  by_cases hj3 : j < 3
  · exact hfirst w' hw' hP j hj3 d
  · by_cases hjk : j + 1 ≤ 2 * k
    · have hr : j - 3 < bounds.length := by omega
      have hjr : j - 3 + 3 = j := by omega
      have hjr4 : j - 3 + 4 = j + 1 := by omega
      have hmem : (fun w => badWord k (j + 1) (vOf ctr j) w) ∈ fs := by
        simp only [fs, badPredsTotal, List.mem_map, List.mem_range]
        exact ⟨j - 3, hr, by rw [hjr, hjr4]⟩
      have hf : badWord k (j + 1) (vOf ctr j) w' = false := by
        simp only [over, List.any_eq_false] at hover
        simpa only [Bool.not_eq_true] using hover _ hmem
      have hg : good k (j + 1) (wordCounts (differenceWord (vOf ctr j) w')) = true := by
        simpa [badWord] using hf
      unfold good at hg
      simp only [Bool.and_eq_true] at hg
      cases d
      · rw [← tally_differenceWord .a _ _ hvj]
        exact hg.1.1
      · rw [← tally_differenceWord .b _ _ hvj]
        exact hg.1.2
      · rw [← tally_differenceWord .c _ _ hvj]
        exact hg.2
    · apply goodColor_late k (j + 1) _ (by omega)
      have := agreeW_le (shiftWord d (vOf ctr j)) w'
      rw [shiftWord_length, hv] at this
      exact this

/-- Products of bank elements are closed under permuting the banks. -/
theorem mem_prods_perm {banks other : List (List Nat)} (h : banks.Perm other) {q : Nat}
    (hq : q ∈ prods banks) : q ∈ prods other := by
  induction h generalizing q with
  | nil => exact hq
  | cons x h ih =>
    rcases List.mem_flatMap.mp hq with ⟨u, hu, hq⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, ih hv, rfl⟩⟩
  | swap x y l =>
    rcases List.mem_flatMap.mp hq with ⟨u, hu, hq⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    rcases List.mem_flatMap.mp hv with ⟨z, hz, hv⟩
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    have hm : u * w ∈ prods (y :: l) :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨z, hz, List.mem_map.mpr ⟨u * w, hm, by
      simp [Nat.mul_left_comm]⟩⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hq)

/-- Kernel check for one row of joint centre histograms. -/
def jointBankRowOK (B : Nat) (m : ColorCounts) (bank : List Nat) (a : Nat) : Bool :=
  (List.range (m.1 + m.2.1 + m.2.2 - a + 1)).all fun b =>
    bank.contains (jointP B m (a, b, m.1 + m.2.1 + m.2.2 - a - b))

/-- All rows for one balanced orientation. -/
def jointBankPartOK (B : Nat) (bankOf : Nat → List Nat) (s i : Nat) : Bool :=
  match (balancedOf s)[i]? with
  | some m => (List.range (s + 1)).all (jointBankRowOK B m (bankOf s))
  | none => true

/-- A joint bank contains the packed joint distribution of every balanced orientation against
every centre histogram of its size. -/
def JointBankFor (B : Nat) (bankOf : Nat → List Nat) (s : Nat) : Prop :=
  ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, jointP B m h ∈ bankOf s

theorem jointBankFor_of_checks (B : Nat) (bankOf : Nat → List Nat) (s : Nat)
    (h0 : jointBankPartOK B bankOf s 0 = true) (h1 : jointBankPartOK B bankOf s 1 = true)
    (h2 : jointBankPartOK B bankOf s 2 = true) : JointBankFor B bankOf s := by
  intro m hm h hh
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hi3 : i < 3 := Nat.lt_of_lt_of_le hi (balancedOf_length s)
  have hpart : jointBankPartOK B bankOf s i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
  have hget' : (balancedOf s)[i]? = some m := by rw [List.getElem?_eq_getElem hi, hget]
  simp only [jointBankPartOK, hget', List.all_eq_true, List.mem_range] at hpart
  have htot := total_of_mem_balancedOf hm
  rcases h with ⟨a, b, c⟩
  have hs := (mem_simplex _ _ _ _).mp hh
  have hrow := hpart a (by omega)
  have hb := List.all_eq_true.mp hrow b (List.mem_range.mpr (by omega))
  rw [show m.1 + m.2.1 + m.2.2 - a - b = c by omega] at hb
  exact List.elem_iff.mp hb

/-- A joint-colour certificate for one block shape: the sorted block sizes, the groups of
equal sizes, the number `split` of narrow windows whose bounds are joint bounds, those
bounds, the depth of the shard tasks, and the one-colour certificate whose window bounds
cover the remaining wide windows (three times, once per colour). -/
structure JointCert where
  shape : List Nat
  groups : List (Nat × Nat)
  split : Nat
  bounds : List Nat
  depth : Nat
  marg : Cert

/-- The mass of the balanced product set. -/
def JointCert.mass (c : JointCert) : Nat := (c.shape.map tauOf).prod

/-- The joint banks, grouped by equal block size. -/
def JointCert.banks (bankOf : Nat → List Nat) (c : JointCert) : JointGroups :=
  c.groups.map fun (s, count) => (count, bankOf s)

/-- The block sizes after expanding every multiplicity. -/
def JointCert.expandedShape (c : JointCert) : List Nat :=
  c.groups.flatMap fun (s, count) => List.replicate count s

/-- The shard tasks: all tasks at the certificate's depth. -/
def JointCert.tasks (bankOf : Nat → List Nat) (c : JointCert) : List JTask :=
  taskShards c.depth (JTask.start (c.banks bankOf))

theorem start_levels_length (bankOf : Nat → List Nat) (c : JointCert) :
    (JTask.start (c.banks bankOf)).levels.length = (c.groups.map Prod.snd).sum := by
  rw [JTask.start, levelsOf_length]
  simp only [JointCert.banks, List.map_map]
  rfl

theorem flatGroups_banks (bankOf : Nat → List Nat) (groups : List (Nat × Nat)) :
    flatGroups (groups.map fun (s, count) => (count, bankOf s)) =
      (groups.flatMap fun (s, count) => List.replicate count s).map bankOf := by
  induction groups with
  | nil => rfl
  | cons gb gs ih =>
    rcases gb with ⟨s, count⟩
    simp only [List.map_cons, List.flatMap_cons, flatGroups, List.map_append]
    rw [List.map_replicate]
    change List.replicate count (bankOf s) ++
      flatGroups (gs.map fun (s, count) => (count, bankOf s)) = _
    rw [ih]

/-- The eleven bounds of the union bound: the joint bounds for the narrow windows, and three
times the one-colour bounds for the wide ones. -/
def JointCert.total (c : JointCert) : List Nat :=
  c.bounds ++ ((c.marg.bounds.drop c.split).map (3 * ·))

/-- The kernel check of the one-colour certificate for the wide windows: the pruned window
check of `PackedWindows`, without the inequality between the bounds and the mass. -/
def margCertOK (bankOf : Nat → List Nat) (c : Cert) : Bool :=
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ maxPart)) && decide (c.bounds.length = 11) &&
    decide (c.mass < B - 1) &&
    windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds)

/-- What a passing one-colour check gives. -/
structure MargFacts (bankOf : Nat → List Nat) (c : Cert) : Prop where
  sizes : ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ maxPart
  len : c.bounds.length = 11
  prod : c.mass < B - 1
  windows : windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds) = true

theorem margCertOK_facts {bankOf : Nat → List Nat} {c : Cert} (hc : margCertOK bankOf c = true) :
    MargFacts bankOf c := by
  simp only [margCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- The checks of a certificate that the kernel runs in one evaluation. -/
def jointCertOK (_bankOf : Nat → List Nat) (c : JointCert) : Bool :=
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ maxPart)) && decide (c.bounds.length = c.split) &&
    decide (c.split ≤ 11) && decide (11 * c.mass < JB) &&
    decide (c.expandedShape = c.shape) && decide (c.depth ≤ (c.groups.map Prod.snd).sum) &&
    decide (c.total.length = 11) && decide (c.total.sum < c.mass) &&
    decide (c.marg.shape = c.shape) && margCertOK bankOf7 c.marg

/-- What a passing certificate check gives. -/
structure JointCertFacts (bankOf : Nat → List Nat) (c : JointCert) : Prop where
  sizes : ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ maxPart
  len : c.bounds.length = c.split
  le : c.split ≤ 11
  prod : 11 * c.mass < JB
  groups : c.expandedShape = c.shape
  depth : c.depth ≤ (c.groups.map Prod.snd).sum
  totalLen : c.total.length = 11
  totalSum : c.total.sum < c.mass
  margShape : c.marg.shape = c.shape
  marg : margCertOK bankOf7 c.marg = true

theorem jointCertOK_facts {bankOf : Nat → List Nat} {c : JointCert}
    (hc : jointCertOK bankOf c = true) : JointCertFacts bankOf c := by
  simp only [jointCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-- **Everything the kernel checks for one certificate.** `Rs` holds the packed reversed
weights of the `split` narrow windows; every shard task has all its leaves within the joint
bounds. -/
structure JointCertChecked (bankOf : Nat → List Nat) (Rs : List Nat) (c : JointCert) : Prop where
  cert : jointCertOK bankOf c = true
  kernels : ∀ r < c.split, Rs.getD r 0 = RstarOf JB (winW r)
  shards : (c.tasks bankOf).all (taskOK jointW Rs c.bounds) = true

/-- The conclusion of a joint certificate for one distribution. -/
def JointSound (c : JointCert) (D : List Nat) : Prop :=
  D.sum = c.mass ∧ ∀ r, r < c.split →
    badL (8 - (r + 4)) (7 + (r + 4)) D ≤ c.bounds.getD r 0

/-- **Joint certificate soundness** for distributions drawn from the appropriate banks. -/
theorem jointCert_sound {bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankOf Rs c)
    (hbank0 : bankOf 0 = [1]) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (f : Fin 9 → List Nat)
    (hzero : ∀ t, n t = 0 → f t = [1])
    (hbank : ∀ t, enc JB (f t) ∈ bankOf (n t))
    (hmass : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t))
    (hnil : ∀ t, f t ≠ [])
    (hdeg : ((List.finRange 9).map fun t => (f t).length - 1).sum = 528) :
    JointSound c (convNest ((List.finRange 9).map f)) := by
  obtain ⟨hsizes, hlen, hle, hprod, hgroups, hdepth, -, -, -, hmarg⟩ :=
    jointCertOK_facts hc.cert
  have hord : c.shape = (typeOrder n).map n := by rw [← hshape, shapeOf]
  have hperm1 : (typeOrder n).Perm ((List.finRange 9).filter fun t => n t != 0) :=
    typeOrder_perm n
  have hne : ∀ t ∈ typeOrder n, n t ≠ 0 := by
    intro t ht
    have := hperm1.mem_iff.mp ht
    simpa using this
  let zs := (List.finRange 9).filter fun t => !(n t != 0)
  have hzs : ∀ D ∈ zs.map f, D = [1] := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hD
    exact hzero t (by simpa [zs] using ht)
  have hperm : ((List.finRange 9).map f).Perm
      ((typeOrder n).map f ++ zs.map f) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have hsum : (convNest ((typeOrder n).map f)).sum = c.mass := by
    rw [sum_convNest, JointCert.mass, hord, List.map_map, List.map_map]
    congr 1
    exact map_congr_mem fun t ht => hmass t (hne t ht)
  have hmassTotal : (convNest ((List.finRange 9).map f)).sum = c.mass := by
    have htail : tail 0 (convNest ((List.finRange 9).map f)) =
        tail 0 (convNest ((typeOrder n).map f)) := by
      rw [tail_convNest_perm hperm, convNest_append_ones _ _ hzs]
    rw [← tail_zero, htail, tail_zero, hsum]
  have hbperm : ((List.finRange 9).map fun t => bankOf (n t)).Perm
      ((typeOrder n).map (fun t => bankOf (n t)) ++ zs.map fun t => bankOf (n t)) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have hmemAll : Forall2 (fun D b => enc JB D ∈ b) ((List.finRange 9).map f)
      ((List.finRange 9).map fun t => bankOf (n t)) :=
    forall2_map (List.finRange 9) fun t _ => hbank t
  have hq0 := mem_prods_perm hbperm (enc_mem_prods hmemAll)
  have hq1 : enc JB (convNest ((List.finRange 9).map f)) ∈
      prods ((typeOrder n).map fun t => bankOf (n t)) :=
    mem_prods_append_ones hq0 (fun b hb => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      have hn : n t = 0 := by simpa [zs] using ht
      rw [hn]
      exact hbank0)
  have he : flatGroups (c.banks bankOf) = c.expandedShape.map bankOf := flatGroups_banks bankOf c.groups
  have hqflat : enc JB (convNest ((List.finRange 9).map f)) ∈
      prods (flatGroups (c.banks bankOf)) := by
    rw [he, hgroups, hord, List.map_map]
    exact hq1
  have hq : enc JB (convNest ((List.finRange 9).map f)) ∈ prodsByGroups (c.banks bankOf) :=
    mem_prodsByGroups_of_flat hqflat
  -- the leaves of the initial task are the leaves of the shard tasks
  have htasks : ∀ s ∈ c.tasks bankOf, taskOK jointW Rs c.bounds s = true :=
    fun s hs => List.all_eq_true.mp hc.shards s hs
  have htask : taskOK jointW Rs c.bounds (JTask.start (c.banks bankOf)) = true :=
    taskOK_of_shards jointW Rs c.bounds c.depth _ (by
      rw [start_levels_length]
      exact hdepth) htasks
  have hleaf : enc JB (convNest ((List.finRange 9).map f)) ∈
      (JTask.start (c.banks bankOf)).leaves := mem_leaves_start hq
  refine ⟨hmassTotal, fun r hr => ?_⟩
  -- the digits of the product
  have hDsnil : ∀ D ∈ (List.finRange 9).map f, D ≠ [] := by
    intro D hD
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hD
    exact hnil t
  have hDslen : (convNest ((List.finRange 9).map f)).length = 529 := by
    rw [convNest_length _ hDsnil]
    simp only [List.map_map, Function.comp_def]
    omega
  have hmt : ((List.finRange 9).map f |>.map List.sum).prod = c.mass := by
    rw [← sum_convNest]
    exact hmassTotal
  have hDsdig : ∀ d ∈ convNest ((List.finRange 9).map f), d < JB := by
    intro d hd
    have hle := le_sum_of_mem hd
    rw [sum_convNest, hmt] at hle
    omega
  have hle := taskOK_le jointW htask hleaf r (by rw [hlen]; exact hr)
  have hw := winP_enc jointW (convNest ((List.finRange 9).map f)) r (Rs.getD r 0)
    (hc.kernels r hr) JB_gt (Nat.le_of_eq hDslen) hDsdig (by rw [sum_convNest, hmt]; exact hprod)
  rw [show (2 ^ jointW : Nat) = JB from rfl] at hw
  rw [hw] at hle
  exact hle

/-- Joint certificate soundness specialized to balanced block and centre histograms. -/
theorem jointCert_sound_dist {bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankOf Rs c)
    (hbanks : ∀ s, s ∈ c.shape → JointBankFor JB bankOf s)
    (hbank0 : bankOf 0 = [1]) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t))
    (hN : sum9 n = 22) :
    JointSound c (convNest ((List.finRange 9).map fun t => distJ (m t) (h t))) := by
  have hz : ∀ t, n t = 0 → distJ (m t) (h t) = [1] := by
    intro t ht
    have hmt := hm t
    have hht := hh t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hh' : h t with ⟨a, b, d⟩
    rw [hh', ht, mem_simplex] at hht
    rw [hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  have hpart : ∀ t, n t ≠ 0 → n t ∈ c.shape := by
    intro t ht
    rw [← hshape, shapeOf]
    exact List.mem_map.mpr ⟨t, (typeOrder_perm n).mem_iff.mpr (by simpa using ht), rfl⟩
  refine jointCert_sound hc hbank0 n hshape _ hz ?_ ?_ ?_ ?_
  · intro t
    by_cases ht : n t = 0
    · rw [hz t ht, ht, hbank0]
      exact List.mem_singleton.mpr rfl
    · rw [← jointP_eq]
      exact hbanks (n t) (hpart t ht) (m t) (hm t) (h t) (hh t)
  · intro t ht
    rw [distJ_sum]
    have hht := (mem_simplex _ _ _ _).mp (hh t)
    rw [hht]
    exact (bankFacts_all (n t) ((jointCertOK_facts hc.cert).sizes (n t) (hpart t ht)).1
      ((jointCertOK_facts hc.cert).sizes (n t) (hpart t ht)).2).mass (m t) (hm t)
  · intro t
    simp [distJ]
  · simp only [distJ_length, Nat.add_sub_cancel]
    have he : (List.finRange 9).map (fun t => 24 * ((h t).1 + (h t).2.1 + (h t).2.2)) =
        (List.finRange 9).map (fun t => 24 * n t) :=
      map_congr_mem fun t _ => congrArg (24 * ·) ((mem_simplex _ _ _ _).mp (hh t))
    rw [he, sum9_eq_map]
    simp only [sum9] at hN ⊢
    omega

theorem sum9_swap (f : Fin 9 → Fin 9 → Nat) :
    sum9 (fun a => sum9 (fun b => f a b)) = sum9 (fun b => sum9 (fun a => f a b)) := by
  simp only [sum9]
  omega

theorem jointCols_sum (m : Fin 9 → ColorCounts) (cs : List (Fin 9 × Digit)) :
    (jointCols m cs).sum = (distCols m cs).sum := by
  unfold jointCols distCols
  rw [sum_convNest, sum_convNest, List.map_map, List.map_map]
  congr 1
  apply map_congr_mem
  intro t _
  simp only [Function.comp_apply]
  rw [distJ_sum, distL_sum]

/-- **The window bounds of the one-colour certificate**, for nine block distributions `f t` of a
profile `n` of the certificate's shape. -/
theorem marg_windows {bankOf : Nat → List Nat} {c : Cert} (hc : MargFacts bankOf c)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (f : Fin 9 → List Nat)
    (hzero : ∀ t, n t = 0 → f t = [1])
    (hbank : ∀ t, n t ≠ 0 → enc B (f t) ∈ bankOf (n t))
    (hmass : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t)) :
    (convNest ((List.finRange 9).map f)).sum = c.mass ∧
      ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map f)) ≤ c.bounds.getD r 0 := by
  obtain ⟨hsizes, hlen, hprod, hok⟩ := hc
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

/-- **The one-colour window bounds of the product set over merged blocks**: for every centre
histogram, the window counts of the product set's one-colour distributions are within the
one-colour certificate's bounds. -/
theorem marg_sound_dist {bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankOf Rs c)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf7 s)
    (n : Fin 9 → Nat) (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t)) (r : Nat) (hr : r < 11) :
    winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map fun t => distL (m t) (h t))) ≤
      c.marg.bounds.getD r 0 := by
  have hf := jointCertOK_facts hc.cert
  have hm' := margCertOK_facts hf.marg
  have hsh : shapeOf n = c.marg.shape := hshape.trans hf.margShape.symm
  have hpart : ∀ t, n t ≠ 0 → BankFacts bankOf7 (n t) := by
    intro t ht
    have hmem : n t ∈ c.marg.shape := by
      rw [← hsh, shapeOf]
      refine List.mem_map.mpr ⟨t, (typeOrder_perm n).mem_iff.mpr (by simpa using ht), rfl⟩
    exact hbanks (n t) (hm'.sizes (n t) hmem).1 (hm'.sizes (n t) hmem).2
  refine (marg_windows hm' hbanks n hsh (fun t => distL (m t) (h t)) ?_ ?_ ?_).2 r hr
  · intro t ht
    have hmt := hm t
    have hht := hh t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hh' : h t with ⟨a, b, d⟩
    rw [hh', ht, mem_simplex] at hht
    rw [hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  · intro t ht
    rw [← distP_eq]
    exact (hpart t ht).mem (m t) (hm t) (h t) (hh t)
  · intro t ht
    have hht := (mem_simplex _ _ _ _).mp (hh t)
    rw [distL_sum, hht]
    exact (hpart t ht).mass (m t) (hm t)

/-- The three colour predicates of a centre and window: a word fails the band in colour `d`. -/
def colourPreds (k i : Nat) (e : Word) : List (Word → Bool) :=
  [Digit.a, Digit.b, Digit.c].map fun d => fun w => !goodColor k i (agreeW (shiftWord d e) w)

/-- Counting is monotone along implication on the members. -/
theorem count_mono_of_imp {α : Type} {p q : α → Bool} : ∀ xs : List α,
    (∀ x ∈ xs, p x = true → q x = true) → count p xs ≤ count q xs
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := count_mono_of_imp xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    show bit (p x) + count p xs ≤ bit (q x) + count q xs
    by_cases hp : p x = true
    · have hq : q x = true := h1 hp
      rw [hp, hq]
      exact Nat.add_le_add_left h2 _
    · have hpf : p x = false := by
        cases hx : p x with
        | true => exact absurd hx hp
        | false => rfl
      rw [hpf]
      show (0 + count p xs ≤ bit (q x) + count q xs)
      have hb : 0 ≤ bit (q x) := Nat.zero_le _
      omega

/-- **A word bad for a centre is bad in at least one colour**, so the words of a set that are
bad for the centre number at most the sum over the colours of the words failing the band in
that colour. -/
theorem count_badWord_le (P : Word → Bool) (k i : Nat) (e : Word)
    (he : e.length = 3 * k + 1) :
    count (fun w => P w && badWord k i e w) (words (3 * k + 1)) ≤
      ((colourPreds k i e).map (fun f => count (fun w => P w && f w) (words (3 * k + 1)))).sum := by
  refine Nat.le_trans (count_mono_of_imp _ ?_) (count_and_over_le (words (3 * k + 1)) P _)
  intro w hw hP
  have hPw : P w = true := ((Bool.and_eq_true _ _).mp hP).1
  have hbad : badWord k i e w = true := ((Bool.and_eq_true _ _).mp hP).2
  have hwl : w.length = 3 * k + 1 := (mem_words_iff_length w _).mp hw
  have hc : ∀ d : Digit, goodColor k i (agreeW (shiftWord d e) w) =
      goodColor k i (tally d (differenceWord e w)) := fun d =>
    by rw [tally_differenceWord d e w (by rw [he, hwl])]
  simp only [over, colourPreds, List.map_cons, List.map_nil, List.any_cons, List.any_nil]
  unfold badWord at hbad
  unfold good wordCounts at hbad
  simp only [Bool.not_eq_true'] at hbad
  simp only [hc, hPw]
  cases h0 : goodColor k i (tally .a (differenceWord e w)) with
  | false => simp
  | true =>
    cases h1 : goodColor k i (tally .b (differenceWord e w)) with
    | false => simp
    | true =>
      cases h2 : goodColor k i (tally .c (differenceWord e w)) with
      | false => simp
      | true => rw [h0, h1, h2] at hbad; exact absurd hbad (by simp)

/-- Three times a number, as a sum of three terms. -/
theorem three_mul (g : Nat) : g + (g + (g + 0)) = 3 * g := by omega

/-- The sum over the three colour predicates, unrolled. Stated over an abstract list so that
the definitional equality check never has to reduce `List.sum` over `List.map`. -/
theorem colourPreds_map_sum {P : Word → Bool} {k i : Nat} {e : Word} {xs : List Word} :
    ((colourPreds k i e).map (fun f => count (fun w => P w && f w) xs)).sum =
      (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.a e) w)) xs +
        (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.b e) w)) xs +
          (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.c e) w)) xs + 0))) := by
  simp only [colourPreds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- The bound for window `r` in the union bound: three times the one-colour bound when
`r ≥ split`. -/
theorem getD_map_of {α : Type} (f : α → Nat) (d : α) : ∀ (l : List α) (i : Nat),
    (l.map f).getD i (f d) = f (l.getD i d)
  | [], _ => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_of f d l i

theorem getD_drop_add {α : Type} (d : α) : ∀ (n i : Nat) (l : List α),
    (l.drop n).getD i d = l.getD (n + i) d
  | 0, i, l => by simp
  | n + 1, i, [] => by simp
  | n + 1, i, x :: l => by
    simp only [List.drop_succ_cons]
    rw [getD_drop_add d n i l, show n + 1 + i = (n + i) + 1 by omega, List.getD_cons_succ]

theorem total_getD_of_lt {c : JointCert} {r : Nat} (hlen : c.bounds.length = c.split)
    (hlt : r < c.split) : c.total.getD r 0 = c.bounds.getD r 0 := by
  rw [JointCert.total, PackedCoeff.getD_append, hlen]
  simp only [hlt, ite_true]

theorem total_getD_of_le {c : JointCert} {r : Nat} (hlen : c.bounds.length = c.split)
    (hle : c.split ≤ r) : c.total.getD r 0 = 3 * c.marg.bounds.getD r 0 := by
  rw [JointCert.total, PackedCoeff.getD_append, hlen]
  simp only [Nat.not_lt.2 hle, ite_false, getD_map_of _ 0, getD_drop_add 0]
  congr 2
  omega

/-- **Tokushige's statement from one joint certificate and a coalescing.** -/
theorem statement7_of_joint_cert {bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankOf Rs c)
    (hbanks : ∀ s, s ∈ c.shape → JointBankFor JB bankOf s)
    (hbanks1 : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf7 s)
    (hbank0 : bankOf 0 = [1])
    (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22) (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hshape : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) β) = c.shape)
    (hband : FirstBands 7 (profile (u 0) (u 1) (u 2)) β
      (fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b))) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  have hf := jointCertOK_facts hc.cert
  have hl : ∀ j, (ctrOf u (u 0) j).length = 3 * 7 + 1 := ctrOf_length u (u 0) hu (hu 0)
  have hv : ∀ j, (vOf (ctrOf u (u 0)) j).length = 22 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  let v2 := vOf (ctrOf u (u 0)) 1
  let v3 := vOf (ctrOf u (u 0)) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hn : profile (u 0) (u 1) (u 2) = fun t => (typesOf v2 v3).count t := rfl
  let m : Fin 9 → ColorCounts := fun b =>
    balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf (blockSize (profile (u 0) (u 1) (u 2)) β b) := fun b =>
    balVec_mem _ _
  rw [hn] at hm hshape
  have hraw : sum9 (fun t => (typesOf v2 v3).count t) = 22 := by
    rw [← sum9_eq_map, ← total_eq_map, total_count, typesOf_length v2 v3 h1, hv]
  have hN : sum9 (blockSize (fun t => (typesOf v2 v3).count t) β) = 22 := by
    unfold blockSize
    rw [sum9_swap, sum9_congr (fun t => sum9_single (β t) (fun _ => (typesOf v2 v3).count t))]
    exact hraw
  -- the joint soundness, for the narrow windows
  have hsound : ∀ e : Word, e.length = 22 →
      JointSound c (jointCols m (blockCols β (cols v2 v3 e))) := fun e he =>
    jointCert_sound_dist hc hbanks hbank0 _ hshape m _ hm
      (wordCounts_esub_blocks_mem β v2 v3 e h1 (by rw [hv, he])) hN
  have hlenb : 2 * 7 ≤ c.total.length + 3 := by rw [hf.totalLen]; omega
  -- the one-colour bounds, for every centre and colour
  have hcol : ∀ (e : Word), e.length = 22 → ∀ (d : Digit) (r : Nat), r < 11 →
      count (fun w => inS ((typesOf v2 v3).map β) m w &&
          !goodColor 7 (r + 4) (agreeW (shiftWord d e) w)) (words 22) ≤
        c.marg.bounds.getD r 0 := by
    intro e he d r hr
    have he' : (shiftWord d e).length = 22 := by rw [shiftWord_length, he]
    have h := count_bad_cols 7 (r + 4) (blockCols β (cols v2 v3 (shiftWord d e))) m
    have hlen : (blockCols β (cols v2 v3 (shiftWord d e))).length = 22 := by
      rw [blockCols_length β v2 v3 _ h1 (by rw [hv, he'])]
      exact hv 1
    rw [hlen] at h
    rw [blockCols_fst β _ _ _ h1 (by rw [hv, he']), blockCols_snd β _ _ _ h1 (by rw [hv, he'])] at h
    rw [h]
    refine marg_sound_dist hc hbanks1 _ hshape m _ hm ?_ r ?_
    · intro t
      exact wordCounts_esub_blocks_mem β v2 v3 (shiftWord d e) h1 (by rw [hv, he']) t
    · exact hr
  have hbad : ∀ r, r < c.total.length →
      count (fun w => inS ((typesOf v2 v3).map β) m w &&
        badWord 7 (r + 4) (vOf (ctrOf u (u 0)) (r + 3)) w) (words (3 * 7 + 1)) ≤
          c.total.getD r 0 := by
    intro r hr
    have he : v2.length = (vOf (ctrOf u (u 0)) (r + 3)).length := by rw [hv, hv]
    by_cases hrs : r < c.split
    · have h := count_total_bad_cols 7 (r + 4)
        (blockCols β (cols v2 v3 (vOf (ctrOf u (u 0)) (r + 3)))) m
        ((blockCols_length β v2 v3 _ h1 he).trans (hv 1))
      rw [blockCols_fst β _ _ _ h1 he, blockCols_snd β _ _ _ h1 he] at h
      rw [h, total_getD_of_lt hf.len hrs]
      exact (hsound _ (hv _)).2 r hrs
    · have hle : c.split ≤ r := Nat.le_of_not_lt hrs
      have hr11 : r < 11 := by
        have := hf.totalLen
        omega
      have hc1 := count_badWord_le (fun w => inS ((typesOf v2 v3).map β) m w) 7 (r + 4)
        (vOf (ctrOf u (u 0)) (r + 3)) (by rw [hv])
      have hsum : ((colourPreds 7 (r + 4) (vOf (ctrOf u (u 0)) (r + 3))).map (fun f =>
          count (fun w => inS ((typesOf v2 v3).map β) m w && f w) (words (3 * 7 + 1)))).sum ≤
          3 * c.marg.bounds.getD r 0 := by
        have e3 : (vOf (ctrOf u (u 0)) (r + 3)).length = 22 := by rw [hv]
        have ha := hcol _ e3 Digit.a r hr11
        have hb := hcol _ e3 Digit.b r hr11
        have hcc := hcol _ e3 Digit.c r hr11
        have h3 : 3 * c.marg.bounds.getD r 0 =
            c.marg.bounds.getD r 0 + (c.marg.bounds.getD r 0 + (c.marg.bounds.getD r 0 + 0)) :=
          (three_mul _).symm
        rw [colourPreds_map_sum, h3]
        exact Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hcc (Nat.le_refl _)))
      refine Nat.le_trans hc1 (Nat.le_trans hsum ?_)
      rw [total_getD_of_le hf.len hle]
      exact Nat.le_refl _
  have hsum : c.total.sum < count (inS ((typesOf v2 v3).map β) m) (words (3 * 7 + 1)) := by
    have h := count_inS_cols (blockCols β (cols v2 v3 v2)) m
    rw [blockCols_fst β _ _ _ h1 rfl, blockCols_length β _ _ _ h1 rfl, hv] at h
    rw [h, ← jointCols_sum, (hsound v2 (hv 1)).1]
    exact hf.totalSum
  obtain ⟨w, hw, hg⟩ := exists_good_word_total_of 7 (ctrOf u (u 0)) hl
    (inS ((typesOf v2 v3).map β) m) (first_three_blocks 7 (ctrOf u (u 0)) hl β m hband)
    c.total hlenb hbad hsum
  exact ⟨w, hw, statement_witness 7 u hu w hw hg⟩

end TokushigeJointCheck

#print axioms TokushigeJointCheck.exists_good_word_total_of
#print axioms TokushigeJointCheck.jointBankFor_of_checks
#print axioms TokushigeJointCheck.marg_windows
#print axioms TokushigeJointCheck.jointCert_sound
#print axioms TokushigeJointCheck.jointCert_sound_dist
#print axioms TokushigeJointCheck.marg_sound_dist
#print axioms TokushigeJointCheck.count_badWord_le
#print axioms TokushigeJointCheck.statement7_of_joint_cert
