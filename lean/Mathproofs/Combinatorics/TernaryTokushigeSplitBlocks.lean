import Mathproofs.Combinatorics.TernaryTokushigeJointK

/-!
# Tokushige's problem: general split-block coordinate redistributions

`TernaryTokushigeBlocks` coalesces whole column types via `β : Fin 9 → Fin 9`. At `k = 8` (one
canonical profile `(2,2,2,2,2,2,4,4,5)`) and `k = 9` (nine canonical profiles), a few profiles
require splitting one or two column types across two different blocks.

This module formalizes arbitrary coordinate redistributions via a multiplicity matrix
`M : Fin 9 → Fin 9 → Nat` (`M t b` coordinates of type `t` assigned to block `b`) with row sums
`∀ t, sum9 (M t) = profile t`:

* `exists_relabel_of_split`: constructs a coordinate block-labelling `bs : List (Fin 9)` of the
  same length as `ts = typesOf v2 v3` realizing `M` exactly (`(ts.zip bs).count (t, b) = M t b`).
* `FirstBandsSplit`: the exact `lo3`/`hi3` early-band conditions on the redistributed blocks.
* `statement_of_shapeCertified_split`: proves `Solvable k u` whenever `shapeOf (splitBlockSize M)`
  satisfies `ShapeCertified k` and `FirstBandsSplit k M m` holds.
-/

namespace TokushigeSplitBlocks

open TernaryCover TernaryContingency TernaryNumericRows BlockDist BlockProduct
open TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open TokushigeJointBlocks TokushigeJointCheck TokushigeSymmetry TokushigeJointK Tokushige7

/-- The size of block `b` under coordinate redistribution `M`. -/
def splitBlockSize (M : Fin 9 → Fin 9 → Nat) (b : Fin 9) : Nat :=
  sum9 fun t => M t b

/-- The symbol counts on block `b` of a word reading `s t` on columns of type `t`. -/
def splitBlockHist (M : Fin 9 → Fin 9 → Nat) (s : Fin 9 → Digit) (b : Fin 9) : ColorCounts :=
  (sum9 fun t => if s t = .a then M t b else 0,
   sum9 fun t => if s t = .b then M t b else 0,
   sum9 fun t => if s t = .c then M t b else 0)

theorem splitBlockHist_total (M : Fin 9 → Fin 9 → Nat) (s : Fin 9 → Digit) (b : Fin 9) :
    (splitBlockHist M s b).1 + (splitBlockHist M s b).2.1 + (splitBlockHist M s b).2.2 =
      splitBlockSize M b := by
  simp only [splitBlockHist, splitBlockSize, ← sum9_add]
  apply sum9_congr
  intro t
  cases s t <;> simp

/-- Early-band bounds for the first three centres on redistributed blocks `M`. -/
def FirstBandsSplit (k : Nat) (M : Fin 9 → Fin 9 → Nat) (m : Fin 9 → ColorCounts) : Prop :=
  ∀ j, j < 3 → ∀ d : Digit,
    k + 1 ≤ sum9 (fun b => lo3 (splitBlockHist M (shiftLetter j d) b) (m b) (splitBlockSize M b)) +
        (j + 1) ∧
      sum9 (fun b => hi3 (splitBlockHist M (shiftLetter j d) b) (m b)) ≤ k + (j + 1)

/-- Decidable check for `FirstBandsSplit` with balanced phases `φ`. -/
def firstBandsSplitOK (k : Nat) (M : Fin 9 → Fin 9 → Nat) (φ : Fin 9 → Nat) : Bool :=
  let m : Fin 9 → ColorCounts := fun b => balVec (splitBlockSize M b) (φ b)
  ([0, 1, 2] : List Nat).all fun j =>
    ([Digit.a, Digit.b, Digit.c] : List Digit).all fun d =>
      decide (k + 1 ≤ sum9 (fun b => lo3 (splitBlockHist M (shiftLetter j d) b) (m b)
          (splitBlockSize M b)) + (j + 1) ∧
        sum9 (fun b => hi3 (splitBlockHist M (shiftLetter j d) b) (m b)) ≤ k + (j + 1))

theorem firstBandsSplit_of_ok {k : Nat} {M : Fin 9 → Fin 9 → Nat} {φ : Fin 9 → Nat}
    (h : firstBandsSplitOK k M φ = true) :
    FirstBandsSplit k M (fun b => balVec (splitBlockSize M b) (φ b)) := by
  simp only [firstBandsSplitOK, List.all_eq_true, decide_eq_true_eq] at h
  intro j hj d
  have hj' : j ∈ ([0, 1, 2] : List Nat) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  have hd' : d ∈ ([Digit.a, Digit.b, Digit.c] : List Digit) := by
    cases d <;> decide
  exact h j hj' d hd'

theorem exists_pos_of_sum9_pos {f : Fin 9 → Nat} (h : 0 < sum9 f) : ∃ b : Fin 9, 0 < f b := by
  unfold sum9 at h
  by_cases h0 : 0 < f 0; · exact ⟨0, h0⟩
  by_cases h1 : 0 < f 1; · exact ⟨1, h1⟩
  by_cases h2 : 0 < f 2; · exact ⟨2, h2⟩
  by_cases h3 : 0 < f 3; · exact ⟨3, h3⟩
  by_cases h4 : 0 < f 4; · exact ⟨4, h4⟩
  by_cases h5 : 0 < f 5; · exact ⟨5, h5⟩
  by_cases h6 : 0 < f 6; · exact ⟨6, h6⟩
  by_cases h7 : 0 < f 7; · exact ⟨7, h7⟩
  by_cases h8 : 0 < f 8; · exact ⟨8, h8⟩
  omega

theorem sum9_eq_zero_iff {f : Fin 9 → Nat} : sum9 f = 0 ↔ ∀ b : Fin 9, f b = 0 := by
  constructor
  · intro h b
    unfold sum9 at h
    rcases b with ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact show f 0 = 0 by omega
    · exact show f 1 = 0 by omega
    · exact show f 2 = 0 by omega
    · exact show f 3 = 0 by omega
    · exact show f 4 = 0 by omega
    · exact show f 5 = 0 by omega
    · exact show f 6 = 0 by omega
    · exact show f 7 = 0 by omega
    · exact show f 8 = 0 by omega
  · intro h
    simp [sum9, h]

/-- **Coordinate relabelling realizing a split matrix `M`**: given any list of column types `ts`
with type counts `ts.count t = sum9 (M t)`, there exists a block-label list `bs` of the same
length such that `(ts.zip bs).count (t, b) = M t b` for all `t, b`. -/
theorem exists_relabel_of_split :
    ∀ (ts : List (Fin 9)) (M : Fin 9 → Fin 9 → Nat),
      (∀ t, ts.count t = sum9 (M t)) →
      ∃ bs : List (Fin 9), bs.length = ts.length ∧ ∀ t b, (List.zip ts bs).count (t, b) = M t b
  | [], M, hM => by
    refine ⟨[], rfl, fun t b => ?_⟩
    have h0 : sum9 (M t) = 0 := by simpa using (hM t).symm
    have htb : M t b = 0 := sum9_eq_zero_iff.mp h0 b
    simp [htb]
  | t0 :: rest, M, hM => by
    have hpos : 0 < sum9 (M t0) := by
      have := hM t0
      simp only [List.count_cons, beq_self_eq_true, ite_true] at this
      omega
    obtain ⟨b0, hb0⟩ := exists_pos_of_sum9_pos hpos
    let M' : Fin 9 → Fin 9 → Nat := fun t b => if t = t0 ∧ b = b0 then M t b - 1 else M t b
    have hM' : ∀ t, rest.count t = sum9 (M' t) := by
      intro t
      have ht := hM t
      by_cases htt : t = t0
      · subst htt
        simp only [List.count_cons, beq_self_eq_true, ite_true] at ht
        have hsum : sum9 (M' t) + 1 = sum9 (M t) := by
          have e : ∀ b, M' t b + (if b0 = b then 1 else 0) = M t b := fun b => by
            by_cases hbb : b = b0
            · subst hbb; simp [M']; omega
            · have hbb' : b0 ≠ b := fun e => hbb e.symm
              simp [M', hbb, hbb']
          have hs := sum9_add (M' t) (fun b => if b0 = b then 1 else 0)
          rw [sum9_congr e] at hs
          rw [sum9_single b0 (fun _ => 1)] at hs
          exact hs.symm
        omega
      · have hneq : (t0 == t) = false := beq_false_of_ne (fun e => htt e.symm)
        simp only [List.count_cons, hneq, Bool.false_eq_true, ite_false, Nat.add_zero] at ht
        rw [ht]
        apply sum9_congr
        intro b
        simp [M', htt]
    obtain ⟨bs', hlen', hcnt'⟩ := exists_relabel_of_split rest M' hM'
    refine ⟨b0 :: bs', by simp [hlen'], fun t b => ?_⟩
    show ((t0, b0) :: List.zip rest bs').count (t, b) = M t b
    rw [List.count_cons, hcnt' t b]
    by_cases htb : t = t0 ∧ b = b0
    · rcases htb with ⟨rfl, rfl⟩
      simp [M']; omega
    · have hne : ((t0, b0) == (t, b)) = false := by
        apply beq_false_of_ne
        intro he
        exact htb ⟨(Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
      simp [M', htb, hne]

/-- Block count of `bs` equals `splitBlockSize M b`. -/
theorem count_bs_of_split {ts bs : List (Fin 9)} {M : Fin 9 → Fin 9 → Nat}
    (hlen : bs.length = ts.length) (hM : ∀ t b, (List.zip ts bs).count (t, b) = M t b) (b : Fin 9) :
    bs.count b = splitBlockSize M b := by
  have h1 : ∀ (l : List (Fin 9 × Fin 9)),
      (l.map Prod.snd).count b = sum9 (fun t => l.count (t, b)) := by
    intro l
    induction l with
    | nil => simp [sum9]
    | cons p ps ih =>
      rcases p with ⟨t₀, b₀⟩
      simp only [List.map_cons, List.count_cons, ih]
      by_cases hbb : b₀ = b
      · subst hbb
        simp only [beq_self_eq_true, ite_true]
        have e : ∀ t, ps.count (t, b₀) + (if ((t₀, b₀) == (t, b₀)) = true then 1 else 0) =
            ps.count (t, b₀) + (if t₀ = t then 1 else 0) := fun t => by
          by_cases htt : t₀ = t <;> simp [htt]
        rw [sum9_congr e, sum9_add, sum9_single t₀ (fun _ => 1)]
      · have hne : (b₀ == b) = false := beq_false_of_ne hbb
        simp only [hne, Bool.false_eq_true, ite_false, Nat.add_zero]
        apply sum9_congr
        intro t
        have hnep : ((t₀, b₀) == (t, b)) = false := beq_false_of_ne (fun e => hbb (Prod.mk.inj e).2)
        simp [hnep]
  have hsnd : (List.zip ts bs).map Prod.snd = bs := map_snd_zip_eq hlen.symm
  rw [← hsnd, h1]
  exact sum9_congr fun t => hM t b

theorem sum9_ite_count_cons (s : Fin 9 → Digit) (d : Digit) (t₀ b₀ b : Fin 9)
    (ps : List (Fin 9 × Fin 9)) :
    (sum9 fun t => if s t = d then ((t₀, b₀) :: ps).count (t, b) else 0) =
      (sum9 fun t => if s t = d then ps.count (t, b) else 0) +
        (if b₀ = b ∧ s t₀ = d then 1 else 0) := by
  have e1 : ∀ t, (if s t = d then ((t₀, b₀) :: ps).count (t, b) else 0) =
      (if s t = d then ps.count (t, b) else 0) +
        (if t₀ = t then (if b₀ = b ∧ s t₀ = d then 1 else 0) else 0) := by
    intro t
    rw [List.count_cons]
    by_cases hsd : s t = d
    · rw [ite_eq_left hsd, ite_eq_left hsd]
      by_cases htt : t₀ = t
      · subst htt
        rw [ite_eq_left rfl]
        by_cases hbb : b₀ = b
        · subst hbb
          have hbeq : ((t₀, b₀) == (t₀, b₀)) = true := beq_self_eq_true _
          simp only [hbeq, ↓reduceIte, hsd, and_true]
        · have hbeq : ((t₀, b₀) == (t₀, b)) = false :=
            beq_false_of_ne (fun e => hbb (Prod.mk.inj e).2)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbb, false_and]
      · have hbeq : ((t₀, b₀) == (t, b)) = false :=
          beq_false_of_ne (fun e => htt (Prod.mk.inj e).1)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ite_eq_right htt]
    · rw [ite_eq_right hsd, ite_eq_right hsd]
      by_cases htt : t₀ = t
      · subst htt; rw [ite_eq_left rfl, ite_eq_right (fun h => hsd h.2)]
      · rw [ite_eq_right htt]
  rw [sum9_congr e1, sum9_add, sum9_single]

theorem tally_esub_zip (s : Fin 9 → Digit) (b : Fin 9) (d : Digit) :
    ∀ (l1 l2 : List (Fin 9)) (w : Word),
      l2.length = l1.length → w.length = l1.length →
      (∀ q ∈ List.zip l1 w, q.2 = s q.1) →
      tally d (esub b (List.zip l2 w)) =
        sum9 fun t => if s t = d then (List.zip l1 l2).count (t, b) else 0
  | [], [], [], _, _, _ => by
    show 0 = sum9 fun t => if s t = d then 0 else 0
    rw [sum9_ite_zero]
  | [], _ :: _, _, h2, _, _ => by simp at h2
  | [], [], _ :: _, _, hw, _ => by simp at hw
  | _ :: _, [], _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, hw, _ => by simp at hw
  | t₀ :: rest, b₀ :: bs', x :: xs, h2, hw, hc => by
    have hlen' : bs'.length = rest.length := by simpa using h2
    have hw' : xs.length = rest.length := by simpa using hw
    have hx : x = s t₀ := hc (t₀, x) (by show (t₀, x) ∈ (t₀, x) :: List.zip rest xs; exact List.mem_cons_self)
    have hc' : ∀ q ∈ List.zip rest xs, q.2 = s q.1 := fun q hq =>
      hc q (by show q ∈ (t₀, x) :: List.zip rest xs; exact List.mem_cons_of_mem _ hq)
    have hih := tally_esub_zip s b d rest bs' xs hlen' hw' hc'
    show tally d (esub b ((b₀, x) :: List.zip bs' xs)) =
      sum9 fun t => if s t = d then ((t₀, b₀) :: List.zip rest bs').count (t, b) else 0
    rw [sum9_ite_count_cons]
    by_cases hbb : b₀ = b
    · subst hbb
      rw [esub_eq _ _ rfl, hx]
      show bit (decide (s t₀ = d)) + tally d (esub b₀ (List.zip bs' xs)) = _
      rw [hih, Nat.add_comm]
      by_cases hsd : s t₀ = d
      · rw [ite_eq_left ⟨rfl, hsd⟩]; simp [hsd, bit]
      · rw [ite_eq_right (fun h => hsd h.2)]; simp [hsd, bit]
    · rw [esub_ne _ _ hbb, hih, ite_eq_right (fun h => hbb h.1), Nat.add_zero]

/-- Symbol counts of a type-constant word on redistributed block `b` equal `splitBlockHist M s b`. -/
theorem esub_split_counts {ts bs : List (Fin 9)} {e : Word} {M : Fin 9 → Fin 9 → Nat}
    {s : Fin 9 → Digit} (hlen : bs.length = ts.length) (he : e.length = ts.length)
    (hconst : ∀ q ∈ List.zip ts e, q.2 = s q.1)
    (hM : ∀ t b, (List.zip ts bs).count (t, b) = M t b) (b : Fin 9) :
    wordCounts (esub b (List.zip bs e)) = splitBlockHist M s b := by
  have hsum : ∀ d : Digit,
      (sum9 fun t => if s t = d then (List.zip ts bs).count (t, b) else 0) =
        (sum9 fun t => if s t = d then M t b else 0) :=
    fun d => sum9_congr fun t => by rw [hM t b]
  unfold wordCounts splitBlockHist
  rw [tally_esub_zip s b .a ts bs e hlen he hconst,
    tally_esub_zip s b .b ts bs e hlen he hconst,
    tally_esub_zip s b .c ts bs e hlen he hconst,
    hsum .a, hsum .b, hsum .c]

/-- **`Statement k` for any profile admitting a split-block redistribution `M` into a
`ShapeCertified k` shape satisfying `FirstBandsSplit`.** -/
theorem statement_of_shapeCertified_split {k : Nat} (hk : 2 ≤ k)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (M : Fin 9 → Fin 9 → Nat) (φ : Fin 9 → Nat)
    (hrow : ∀ t, profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) t = sum9 (M t))
    (hcert : ShapeCertified k (shapeOf (splitBlockSize M)))
    (hband : FirstBandsSplit k M (fun b => balVec (splitBlockSize M b) (φ b))) :
    Solvable k u := by
  let u0 := u ⟨0, by omega⟩
  have hl : ∀ j, (ctrOf u u0 j).length = 3 * k + 1 := ctrOf_length u u0 hu (hu _)
  have hv : ∀ j, (vOf (ctrOf u u0) j).length = 3 * k + 1 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]; exact hl 0
  have hc0 : ctrOf u u0 0 = u ⟨0, by omega⟩ := by simp [ctrOf]
  have hc1 : ctrOf u u0 1 = u ⟨1, by omega⟩ := by
    simp only [ctrOf, show 1 < 3 * k + 1 by omega, ↓reduceDIte]
  have hc2 : ctrOf u u0 2 = u ⟨2, by omega⟩ := by
    simp only [ctrOf, show 2 < 3 * k + 1 by omega, ↓reduceDIte]
  let v2 := vOf (ctrOf u u0) 1
  let v3 := vOf (ctrOf u u0) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  let ts := typesOf v2 v3
  have hts_len : ts.length = 3 * k + 1 := by
    show (typesOf v2 v3).length = 3 * k + 1
    rw [typesOf_length v2 v3 h1, hv]
  have hts_cnt : ∀ t, ts.count t = sum9 (M t) := fun t => by
    have hprof : profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) t = ts.count t := by
      simp only [ts, v2, v3, vOf, hc0, hc1, hc2]; rfl
    rw [← hprof, hrow t]
  obtain ⟨bs, hbs_ts, hzipM⟩ := exists_relabel_of_split ts M hts_cnt
  have hbs : bs.length = 3 * k + 1 := hbs_ts.trans hts_len
  have hcnt : ∀ b, bs.count b = splitBlockSize M b := count_bs_of_split hbs_ts hzipM
  let m : Fin 9 → ColorCounts := fun b => balVec (splitBlockSize M b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf (bs.count b) := fun b => by rw [hcnt b]; exact balVec_mem _ _
  have hsh : shapeOf (fun b => bs.count b) = shapeOf (splitBlockSize M) := by
    congr 1; funext b; exact hcnt b
  obtain ⟨bounds, hblen, hsum, hbad⟩ := hcert bs m hbs hsh hm
  -- Prove the first three centres are good for every word `w ∈ inS bs m`
  have hfirst : ∀ w : Word, w.length = 3 * k + 1 → inS bs m w = true →
      ∀ j, j < 3 → ∀ d : Digit, goodColor k (j + 1) (agreeW (shiftWord d (vOf (ctrOf u u0) j)) w) = true := by
    intro w hw hS j hj3 d
    have hgood : ∀ (g : Digit → Digit → Digit),
        (∀ y z, g y z = shiftLetter j d (typeOf y z)) →
        shiftWord d (vOf (ctrOf u u0) j) = List.zipWith g v2 v3 →
        goodColor k (j + 1) (agreeW (shiftWord d (vOf (ctrOf u u0) j)) w) = true := by
      intro g hg hword
      let e := List.zipWith g v2 v3
      have he_len : e.length = 3 * k + 1 := by
        simp only [e, List.length_zipWith, v2, v3, hv 1, hv 2, Nat.min_self]
      have hconst : ∀ q ∈ List.zip ts e, q.2 = shiftLetter j d q.1 := by
        have hcols : ∀ a b : Word, List.zip (typesOf a b) (List.zipWith g a b) =
            cols a b (List.zipWith g a b) := by
          intro a
          induction a with
          | nil => intro b; cases b <;> rfl
          | cons y ys ih =>
            intro b
            cases b with
            | nil => rfl
            | cons z zs =>
              show (typeOf y z, g y z) :: List.zip (typesOf ys zs) (List.zipWith g ys zs) =
                (typeOf y z, g y z) :: cols ys zs (List.zipWith g ys zs)
              rw [ih zs]
        rw [show ts = typesOf v2 v3 from rfl, show e = List.zipWith g v2 v3 from rfl, hcols v2 v3]
        exact cols_const (shiftLetter j d) g hg v2 v3
      let bc := List.zip bs e
      have hfst : bc.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he_len])
      have hsnd : bc.map Prod.snd = e := map_snd_zip_eq (by rw [hbs, he_len])
      have hbc_len : bc.length = w.length := by rw [List.length_zip, hbs, he_len, hw, Nat.min_self]
      have hblock : ∀ b : Fin 9,
          lo3 (splitBlockHist M (shiftLetter j d) b) (m b) (splitBlockSize M b) ≤
            agreeW (esub b bc) (selectT (kindMask b bc) w) ∧
          agreeW (esub b bc) (selectT (kindMask b bc) w) ≤
            hi3 (splitBlockHist M (shiftLetter j d) b) (m b) := by
        intro b
        have hx : wordCounts (esub b bc) = splitBlockHist M (shiftLetter j d) b :=
          esub_split_counts hbs_ts (he_len.trans hts_len.symm) hconst hzipM b
        have hy : wordCounts (selectT (kindMask b bc) w) = m b := by
          have hm' := List.all_eq_true.mp hS b (List.mem_finRange b)
          simp only [decide_eq_true_eq] at hm'
          rw [kindMask_map, hfst]
          exact hm'
        have hl' : (esub b bc).length = (selectT (kindMask b bc) w).length := by
          rw [selectT_length _ w (by rw [kindMask_length, hbc_len]), nTrue_kindMask]
        have hsize : (esub b bc).length = splitBlockSize M b := by
          rw [← wordCounts_total (esub b bc), hx, splitBlockHist_total]
        have hb := agree_bounds (esub b bc) (selectT (kindMask b bc) w) hl'
        rw [hx, hy, hsize] at hb
        exact hb
      have hlo : sum9 (fun b => lo3 (splitBlockHist M (shiftLetter j d) b) (m b) (splitBlockSize M b)) ≤
          agreeW e w := by
        rw [← hsnd, agree_kinds (List.finRange 9) nodup_finRange9 bc
          (fun c _ => List.mem_finRange c.1) w, ← sum9_eq_map]
        exact sum_finRange_le fun b => (hblock b).1
      have hhi : agreeW e w ≤ sum9 (fun b => hi3 (splitBlockHist M (shiftLetter j d) b) (m b)) := by
        rw [← hsnd, agree_kinds (List.finRange 9) nodup_finRange9 bc
          (fun c _ => List.mem_finRange c.1) w, ← sum9_eq_map]
        exact sum_finRange_le fun b => (hblock b).2
      have hjb := hband j hj3 d
      dsimp only at hjb
      rw [hword]
      unfold goodColor
      simp only [decide_eq_true_eq]
      change k + 1 ≤ agreeW e w + (j + 1) ∧ agreeW e w ≤ k + (j + 1)
      have hlo' : sum9 (fun b => lo3 (splitBlockHist M (shiftLetter j d) b)
          (balVec (splitBlockSize M b) (φ b)) (splitBlockSize M b)) ≤ agreeW e w := hlo
      have hhi' : agreeW e w ≤ sum9 (fun b => hi3 (splitBlockHist M (shiftLetter j d) b)
          (balVec (splitBlockSize M b) (φ b))) := hhi
      omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · refine hgood (fun _ _ => d) (fun _ _ => by simp [shiftLetter, typeLetter, ofCode, addDigit_a_left]) ?_
      show shiftWord d (vOf (ctrOf u u0) 0) = _
      rw [zipWith_const d v2 v3 h1, hv 1]
      simp only [vOf, differences_self, hl 0, shiftWord, List.map_replicate]
      cases d <;> rfl
    · refine hgood (fun y _ => addDigit y d) (fun y z => by
        simp only [shiftLetter, typeLetter, ite_true]; rw [ofCode_typeOf_div]) ?_
      rw [zipWith_left (fun y => addDigit y d) v2 v3 h1]; rfl
    · refine hgood (fun _ z => addDigit z d) (fun y z => by
        simp only [shiftLetter, typeLetter, show (2 : Nat) ≠ 1 by decide, ite_false, ite_true]
        rw [ofCode_typeOf_mod]) ?_
      rw [zipWith_right (fun z => addDigit z d) v2 v3 h1]; rfl
  obtain ⟨w, hw, hg⟩ := exists_good_word_total_of k (ctrOf u u0) hl (inS bs m) hfirst
    bounds (by omega) (fun r hr => hbad r (by omega) _ (hv _)) hsum
  exact ⟨w, hw, statement_witness k u hu w hw hg⟩

end TokushigeSplitBlocks
