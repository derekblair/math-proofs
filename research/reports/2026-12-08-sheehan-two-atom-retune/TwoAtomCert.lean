import TwoAtomDefs
import TwoAtomAnalytic
import TwoAtomData

/-!
# Two-atom barrier: certificates for the two atoms

This file proves the two atom lemmas of `paper.tex`, Section 4. It proves
only the lower bounds that the headline theorem needs:

* `pos_atom` (Lemma 2): in an intact block `j` with `t_j ≡ ρ`, the atom
  `E⁺ = (∅, R⁺)` lies in `ℬ_ρ`, has `|R⁺| = 11`, and satisfies
  `Φ(E⁺) ≥ (1 + 15α¹⁵)¹¹`. The paper states `Λ₀(r) = 15α¹⁵`; here only
  `≥` is proved, from 15 certified filler atoms per `r`.
* `zero_atom` (Lemma 3): in an intact block `j` with `t_j ≢ ρ`, the atom
  `E⁰ = (N_H[w], ∅)` lies in `ℬ_ρ`, has `|Z⁰| = 15`, and satisfies
  `Φ(E⁰) ≥ P₀⁽ᵗ⁾(α, β)`. For each of the fifteen `z ∈ Z⁰` the kernel checks
  that the distinct certified atoms with `z ∈ R` have exactly the shape
  counts in Table 1, which gives `Λ₁(z) ≥` the Table 1 polynomial.
  Completeness of the enumeration (equality in Table 1) is not needed and
  is not proved.

The certified atoms are read from `TwoAtomData.lean`, which is untrusted.
Every fact used from it is decided by the kernel (`decide +kernel`):
closures, minimal transversals, distinctness and shape counts.
`mem_family_of_checkAtom` is the bridge from these list checks to
membership in `ℬ_ρ` as defined in `TwoAtomDefs.lean`.
-/

namespace TwoAtom

open Finset

/-! ## Computable mirrors of the definitions -/

/-- `D_v` as an increasing list. -/
def closureL (v : ℕ) : List ℕ := (List.range 384).filter fun u => u == v || green v u

theorem mem_closureL {v u : ℕ} : u ∈ closureL v ↔ u < 384 ∧ (u = v ∨ green v u = true) := by
  simp [closureL, List.mem_filter, List.mem_range]

theorem closureL_nodup (v : ℕ) : (closureL v).Nodup := List.nodup_range.filter _

theorem closedNbhd_eq (v : ℕ) : closedNbhd v = (closureL v).toFinset := by
  ext u
  simp [closedNbhd, V, mem_closureL]

/-- Two closures with the same vertex set are the same list. -/
theorem closureL_eq_of_toFinset_eq {u u' : ℕ} (h : (closureL u).toFinset = (closureL u').toFinset) :
    closureL u = closureL u' := by
  unfold closureL
  apply List.filter_congr
  intro x hx
  have hx' : x < 384 := List.mem_range.mp hx
  have := congrArg (x ∈ ·) h
  simp only [List.mem_toFinset, mem_closureL, hx', true_and] at this
  rw [Bool.eq_iff_iff]
  simpa [Bool.or_eq_true, beq_iff_eq] using this

/-- `a - 1 mod 384`. -/
def predV (a : ℕ) : ℕ := (a + 383) % 384

/-- `a + 1 mod 384`. -/
def succV (a : ℕ) : ℕ := (a + 1) % 384

theorem mem_Bside {ρ x : ℕ} (hρ : ρ < 384) : x ∈ Bside ρ ↔ x < 384 ∧ x % 2 ≠ ρ % 2 := by
  unfold Bside V
  rw [Finset.mem_filter, Finset.mem_range]
  unfold pathPos
  omega

theorem mem_Aside {ρ x : ℕ} (hρ : ρ < 384) :
    x ∈ Aside ρ ↔ x < 384 ∧ x % 2 = ρ % 2 ∧ x ≠ ρ := by
  unfold Aside V
  rw [Finset.mem_filter, Finset.mem_range]
  unfold pathPos
  omega

theorem pathNbrs_eq {ρ a : ℕ} (ha : a < 384) (hpar : a % 2 = ρ % 2) :
    pathNbrs ρ a = {predV a, succV a} := by
  ext x
  unfold pathNbrs V
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  unfold red predV succV
  omega

/-! ## The minimal-transversal check -/

/-- List test, for a closure `D` and a root of parity `π`. It checks that `R`
is a set of vertices, meets every constraint `{a - 1, a + 1}` (`a ∈ D` of
parity `π`), avoids `Z_D`, and that each `r ∈ R` has a private constraint
`{a - 1, a + 1}`, one whose other vertex is not in `R`. -/
def checkAtom (π : ℕ) (D R : List ℕ) : Bool :=
  R.all (fun r => decide (r < 384)) &&
  D.all (fun a => decide (a % 2 ≠ π) || decide (predV a ∈ R) || decide (succV a ∈ R)) &&
  R.all (fun r => !(decide (r ∈ D) && decide (r % 2 ≠ π))) &&
  R.all (fun r => D.any fun a => decide (a % 2 = π) &&
      ((decide (predV a = r) && !decide (succV a ∈ R)) ||
        (decide (succV a = r) && !decide (predV a ∈ R))))

theorem checkAtom_iff {π : ℕ} {D R : List ℕ} :
    checkAtom π D R = true ↔
      (∀ r ∈ R, r < 384) ∧ (∀ a ∈ D, a % 2 = π → predV a ∈ R ∨ succV a ∈ R) ∧
      (∀ r ∈ R, r ∈ D → r % 2 = π) ∧
      (∀ r ∈ R, ∃ a ∈ D, a % 2 = π ∧
        ((predV a = r ∧ succV a ∉ R) ∨ (succV a = r ∧ predV a ∉ R))) := by
  simp only [checkAtom, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, fun a ha hp => ?_, fun r hr hd => ?_, h4⟩
    · rcases h2 a ha with (h | h) | h
      · exact absurd hp h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h3 r hr with h | h
      · exact absurd hd h
      · exact not_not.mp h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, fun a ha => ?_⟩, fun r hr => ?_⟩, h4⟩
    · by_cases hp : a % 2 = π
      · rcases h2 a ha hp with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · exact Or.inl (Or.inl hp)
    · by_cases hd : r ∈ D
      · exact Or.inr (not_not.mpr (h3 r hr hd))
      · exact Or.inl hd

/-- The bridge from the list check to membership in `ℬ_ρ`. -/
theorem mem_family_of_checkAtom {ρ v : ℕ} {R : List ℕ} (hρ : ρ < 384) (hv : v < 384)
    (hρv : ρ ∉ closureL v) (hc : checkAtom (ρ % 2) (closureL v) R = true) :
    (((closureL v).filter fun x => decide (x % 2 ≠ ρ % 2)).toFinset, R.toFinset) ∈ family ρ := by
  obtain ⟨hR384, hcover, hdisj, hpriv⟩ := checkAtom_iff.mp hc
  unfold family
  rw [Finset.mem_biUnion]
  refine ⟨v, ?_, ?_⟩
  · rw [Finset.mem_filter, closedNbhd_eq, List.mem_toFinset]
    exact ⟨Finset.mem_range.mpr hv, hρv⟩
  rw [Finset.mem_image]
  refine ⟨R.toFinset, ?_, ?_⟩
  · unfold minTransversals
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun r hr => Finset.mem_range.mpr (hR384 r (List.mem_toFinset.mp hr)), ?_, ?_, ?_⟩
    · -- `R` meets every constraint
      intro f hf
      unfold constraints at hf
      rw [Finset.mem_image] at hf
      obtain ⟨a, ha, rfl⟩ := hf
      rw [Finset.mem_inter, closedNbhd_eq, List.mem_toFinset, mem_Aside hρ] at ha
      obtain ⟨haD, ha384, hapar, -⟩ := ha
      rw [pathNbrs_eq ha384 hapar]
      rcases hcover a haD hapar with h | h
      · exact ⟨predV a, Finset.mem_inter.mpr ⟨by simp, List.mem_toFinset.mpr h⟩⟩
      · exact ⟨succV a, Finset.mem_inter.mpr ⟨by simp, List.mem_toFinset.mpr h⟩⟩
    · -- no proper subset of `R` is a transversal
      intro S hS hT
      rw [Finset.mem_ssubsets] at hS
      obtain ⟨r, hrR, hrS⟩ := Finset.exists_of_ssubset hS
      obtain ⟨a, haD, hapar, hcase⟩ := hpriv r (List.mem_toFinset.mp hrR)
      have ha384 : a < 384 := (mem_closureL.mp haD).1
      have haρ : a ≠ ρ := fun h => hρv (h ▸ haD)
      have hf : pathNbrs ρ a ∈ constraints ρ (closedNbhd v) := by
        unfold constraints
        refine Finset.mem_image_of_mem _ ?_
        rw [Finset.mem_inter, closedNbhd_eq, List.mem_toFinset, mem_Aside hρ]
        exact ⟨haD, ha384, hapar, haρ⟩
      obtain ⟨y, hy⟩ := hT _ hf
      rw [Finset.mem_inter, pathNbrs_eq ha384 hapar, Finset.mem_insert,
        Finset.mem_singleton] at hy
      obtain ⟨hy1, hyS⟩ := hy
      have hyR : y ∈ R := List.mem_toFinset.mp (hS.1 hyS)
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy1 with rfl | rfl
      · exact hrS (h1 ▸ hyS)
      · exact h2 hyR
      · exact h2 hyR
      · exact hrS (h1 ▸ hyS)
    · -- `R` avoids `Z_D`
      rw [Finset.disjoint_left]
      intro r hrR hrZ
      unfold zeroSet at hrZ
      rw [Finset.mem_inter, closedNbhd_eq, List.mem_toFinset, mem_Bside hρ] at hrZ
      exact hrZ.2.2 (hdisj r (List.mem_toFinset.mp hrR) hrZ.1)
  · -- the zero set
    refine Prod.ext ?_ rfl
    ext x
    simp only [zeroSet, closedNbhd_eq, Finset.mem_inter, List.mem_toFinset, mem_Bside hρ,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, -, hp⟩; exact ⟨hx, hp⟩
    · rintro ⟨hx, hp⟩; exact ⟨hx, (mem_closureL.mp hx).1, hp⟩

/-! ## List utilities -/

/-- Strictly increasing list. -/
def strictInc : List ℕ → Bool
  | a :: b :: l => decide (a < b) && strictInc (b :: l)
  | _ => true

theorem strictInc_pairwise : ∀ {l : List ℕ}, strictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictInc_pairwise h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem strictInc_nodup {l : List ℕ} (h : strictInc l = true) : l.Nodup :=
  (strictInc_pairwise h).imp ne_of_lt

/-- `Σ_{x ∈ l} 2ˣ`. -/
def encL (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum

theorem encL_eq {l : List ℕ} (h : l.Nodup) : encL l = ∑ x ∈ l.toFinset, 2 ^ x :=
  (List.sum_toFinset (fun x => 2 ^ x) h).symm

/-! ## Shape counts and Table 1 -/

/-- Number of occurrences of the shape `s` in `l`. -/
def cnt (s : ℕ × ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.filter fun x => decide (x = s)).length

/-- `Σ_{(i, k) ∈ l} aⁱ bᵏ`. -/
def shapeSum (l : List (ℕ × ℕ)) (a b : ℝ) : ℝ := (l.map fun s => a ^ s.1 * b ^ s.2).sum

/-- The shapes in `l` occur with exactly the multiplicities in the row `T`. -/
def countsOK (l : List (ℕ × ℕ)) (T : Row) : Bool :=
  decide (T.map Prod.fst).Nodup && T.all (fun x => decide (cnt x.1 l = x.2)) &&
    l.all fun s => decide (s ∈ T.map Prod.fst)

theorem shapeSum_split (l : List (ℕ × ℕ)) (s : ℕ × ℕ) (a b : ℝ) :
    shapeSum l a b = (cnt s l : ℝ) * (a ^ s.1 * b ^ s.2) +
      shapeSum (l.filter fun y => !decide (y = s)) a b := by
  induction l with
  | nil => simp [shapeSum, cnt]
  | cons y l ih =>
    by_cases h : y = s
    · subst h
      have e1 : (y :: l).filter (fun x => decide (x = y)) =
          y :: l.filter (fun x => decide (x = y)) := by simp
      have e2 : (y :: l).filter (fun x => !decide (x = y)) =
          l.filter (fun x => !decide (x = y)) := by simp
      simp only [shapeSum, cnt] at ih ⊢
      rw [e1, e2, List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast; ring
    · have e1 : (y :: l).filter (fun x => decide (x = s)) =
          l.filter (fun x => decide (x = s)) := by simp [h]
      have e2 : (y :: l).filter (fun x => !decide (x = s)) =
          y :: l.filter (fun x => !decide (x = s)) := by simp [h]
      simp only [shapeSum, cnt] at ih ⊢
      rw [e1, e2, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      ring

theorem shapeSum_eq_rowEval (a b : ℝ) :
    ∀ (T : Row) (l : List (ℕ × ℕ)), countsOK l T = true → shapeSum l a b = rowEval T a b
  | [], l, h => by
    simp only [countsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.map_nil, List.not_mem_nil] at h
    have hl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs => h.2 s hs
    subst hl
    simp [shapeSum, rowEval]
  | x :: T, l, h => by
    simp only [countsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnd, hc⟩, hl⟩ := h
    rw [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    have hrest : countsOK (l.filter fun y => !decide (y = x.1)) T = true := by
      simp only [countsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨hnd'.2, fun y hy => ?_⟩, fun s hs => ?_⟩
      · have hne : y.1 ≠ x.1 := fun he => hnd'.1 (he ▸ List.mem_map_of_mem hy)
        rw [← hc y (List.mem_cons_of_mem _ hy)]
        unfold cnt
        rw [List.filter_filter]
        congr 1
        apply List.filter_congr
        intro z _
        by_cases hz : z = y.1
        · subst hz; simp [hne]
        · simp [hz]
      · rw [List.mem_filter] at hs
        have hsT := hl s hs.1
        have hne : s ≠ x.1 := by simpa using hs.2
        simp only [List.map_cons, List.mem_cons] at hsT
        exact hsT.resolve_left hne
    rw [shapeSum_split l x.1 a b, shapeSum_eq_rowEval a b T _ hrest, hc x (List.mem_cons_self ..)]
    simp only [rowEval, List.map_cons, List.sum_cons]

/-! ## Zero-load certificates (paper, Lemma 3 and Table 1) -/

/-- Witness centres `(v, D_v)` of a block certificate. -/
abbrev Centres := List (ℕ × List ℕ)

/-- Certified atoms `(k, R)`; the closure is that of centre number `k`. -/
abbrev Entries := List (ℕ × List ℕ)

/-- The `k`-th centre. -/
def lookup : Centres → ℕ → Option (ℕ × List ℕ)
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, k + 1 => lookup cs k

theorem lookup_mem : ∀ {cs : Centres} {k : ℕ} {c : ℕ × List ℕ}, lookup cs k = some c → c ∈ cs
  | [], _, _, h => by simp [lookup] at h
  | c :: cs, 0, d, h => by simp only [lookup, Option.some.injEq] at h; subst h; simp
  | c :: cs, k + 1, d, h => List.mem_cons_of_mem _ (lookup_mem (k := k) h)

/-- The zero set `Z_D` (as a list) of entry `e`, for roots of parity `π`. -/
def zlist (π : ℕ) (cs : Centres) (e : ℕ × List ℕ) : List ℕ :=
  match lookup cs e.1 with
  | some c => c.2.filter fun x => decide (x % 2 ≠ π)
  | none => []

/-- The specification `(Z, R)` certified by entry `e`. -/
def spec (π : ℕ) (cs : Centres) (e : ℕ × List ℕ) : Atom := ((zlist π cs e).toFinset, e.2.toFinset)

/-- A sort key determined by `spec`: `enc Z * 2³⁸⁴ + enc R`. -/
def sortKey (π : ℕ) (cs : Centres) (e : ℕ × List ℕ) : ℕ := encL (zlist π cs e) * 2 ^ 384 + encL e.2

/-- Each centre is a vertex of block `j` whose stored closure is `D_v`, and the
closure lies in block `j`. -/
def centresOK (j : ℕ) (cs : Centres) : Bool :=
  cs.all fun c => decide (c.1 < 384) && decide (closureL c.1 = c.2) &&
    c.2.all fun x => decide (x / 96 = j)

/-- Entry `e` is a minimal transversal of its centre's constraints, as an
increasing list. -/
def entryOK (π : ℕ) (cs : Centres) (e : ℕ × List ℕ) : Bool :=
  strictInc e.2 && match lookup cs e.1 with
    | some c => checkAtom π c.2 e.2
    | none => false

/-- The shapes `(|Z|, |R|)` of the certified atoms with `z ∈ R`. -/
def shapes (π : ℕ) (cs : Centres) (es : Entries) (z : ℕ) : List (ℕ × ℕ) :=
  (es.filter fun e => decide (z ∈ e.2)).map fun e => ((zlist π cs e).length, e.2.length)

/-- The shape counts at `zs` match the rows `rows`, position by position. -/
def loadsOK (π : ℕ) (cs : Centres) (es : Entries) : List ℕ → List Row → Bool
  | [], [] => true
  | z :: zs, T :: Ts => countsOK (shapes π cs es z) T && loadsOK π cs es zs Ts
  | _, _ => false

/-- The centre `w` of the pure-zero atom: local `23` (`t = 1`) or `16` (`t = 0`). -/
def zeroCentre (j : ℕ) : ℕ := 96 * j + if j % 2 = 1 then 23 else 16

/-- The full zero-block check for block `j` and roots of parity `1 - j % 2`. -/
def zeroCheck (j : ℕ) (cs : Centres) (es : Entries) : Bool :=
  centresOK j cs && es.all (entryOK (1 - j % 2) cs) &&
    strictInc (es.map (sortKey (1 - j % 2) cs)) &&
    (closureL (zeroCentre j)).all (fun x => decide (x % 2 ≠ 1 - j % 2) && decide (x / 96 = j)) &&
    loadsOK (1 - j % 2) cs es (closureL (zeroCentre j)) (rowsOf (j % 2))

/-- The certificate data of block `j`. -/
def certCentres : ℕ → Centres
  | 0 => Data.centres0
  | 1 => Data.centres1
  | 2 => Data.centres2
  | _ => Data.centres3

/-- The certificate data of block `j`. -/
def certEntries : ℕ → Entries
  | 0 => Data.atoms0
  | 1 => Data.atoms1
  | 2 => Data.atoms2
  | _ => Data.atoms3

theorem zeroCheck0 : zeroCheck 0 (certCentres 0) (certEntries 0) = true := by decide +kernel
theorem zeroCheck1 : zeroCheck 1 (certCentres 1) (certEntries 1) = true := by decide +kernel
theorem zeroCheck2 : zeroCheck 2 (certCentres 2) (certEntries 2) = true := by decide +kernel
theorem zeroCheck3 : zeroCheck 3 (certCentres 3) (certEntries 3) = true := by decide +kernel

theorem zeroCheck_ok : ∀ j < 4, zeroCheck j (certCentres j) (certEntries j) = true
  | 0, _ => zeroCheck0
  | 1, _ => zeroCheck1
  | 2, _ => zeroCheck2
  | 3, _ => zeroCheck3

/-! ### Soundness of the zero-block check -/

section ZeroBlock

variable {π j : ℕ} {cs : Centres} {es : Entries}

theorem centresOK_iff : centresOK j cs = true ↔
    ∀ c ∈ cs, c.1 < 384 ∧ closureL c.1 = c.2 ∧ ∀ x ∈ c.2, x / 96 = j := by
  simp [centresOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

theorem entryOK_spec {e : ℕ × List ℕ} (h : entryOK π cs e = true) :
    strictInc e.2 = true ∧ ∃ c, lookup cs e.1 = some c ∧ checkAtom π c.2 e.2 = true := by
  unfold entryOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  revert h
  cases hl : lookup cs e.1 with
  | none => simp
  | some c => intro h; exact ⟨c, rfl, h.2⟩

theorem zlist_of_lookup {e : ℕ × List ℕ} {c : ℕ × List ℕ} (h : lookup cs e.1 = some c) :
    zlist π cs e = c.2.filter fun x => decide (x % 2 ≠ π) := by
  unfold zlist; rw [h]

theorem zlist_nodup (hcs : centresOK j cs = true) (e : ℕ × List ℕ) : (zlist π cs e).Nodup := by
  unfold zlist
  split
  · next c hc =>
    have := ((centresOK_iff.mp hcs) c (lookup_mem hc)).2.1
    rw [← this]
    exact (closureL_nodup _).filter _
  · exact List.nodup_nil

/-- Every certified entry is an atom of `ℬ_ρ`. -/
theorem spec_mem {ρ : ℕ} (hρ : ρ < 384) (hpar : ρ % 2 = π) (hblk : ρ / 96 ≠ j)
    (hcs : centresOK j cs = true) {e : ℕ × List ℕ} (he : entryOK π cs e = true) :
    spec π cs e ∈ family ρ := by
  obtain ⟨-, c, hc, hchk⟩ := entryOK_spec he
  obtain ⟨hc384, hcl, hcblk⟩ := (centresOK_iff.mp hcs) c (lookup_mem hc)
  rw [← hcl] at hchk hcblk
  have hρc : ρ ∉ closureL c.1 := fun h => hblk (hcblk ρ h)
  subst hpar
  have := mem_family_of_checkAtom hρ hc384 hρc hchk
  unfold spec
  rw [zlist_of_lookup hc, ← hcl]
  exact this

/-- The sort key is a function of the specification. -/
theorem sortKey_eq (hcs : centresOK j cs = true) {e : ℕ × List ℕ} (he : entryOK π cs e = true) :
    sortKey π cs e = (∑ x ∈ (spec π cs e).1, 2 ^ x) * 2 ^ 384 + ∑ x ∈ (spec π cs e).2, 2 ^ x := by
  unfold sortKey spec
  rw [encL_eq (zlist_nodup hcs e), encL_eq (strictInc_nodup (entryOK_spec he).1)]

/-- The certified atoms are distinct. -/
theorem specs_nodup (hcs : centresOK j cs = true) (hes : ∀ e ∈ es, entryOK π cs e = true)
    (hkeys : strictInc (es.map (sortKey π cs)) = true) : (es.map (spec π cs)).Nodup := by
  have hp := strictInc_pairwise hkeys
  rw [List.pairwise_map] at hp
  rw [List.Nodup, List.pairwise_map]
  refine hp.imp_of_mem fun {e e'} he he' hlt heq => ?_
  rw [sortKey_eq hcs (hes e he), sortKey_eq hcs (hes e' he'), heq] at hlt
  exact lt_irrefl _ hlt

theorem weight_spec (hcs : centresOK j cs = true) {e : ℕ × List ℕ} (he : entryOK π cs e = true)
    (α β : ℝ) : weight α β (spec π cs e) = α ^ (zlist π cs e).length * β ^ e.2.length := by
  unfold weight spec
  rw [List.toFinset_card_of_nodup (zlist_nodup hcs e),
    List.toFinset_card_of_nodup (strictInc_nodup (entryOK_spec he).1)]

/-- `Λ₁(z)` is at least the Table 1 polynomial certified at `z`. -/
theorem load1_ge {ρ : ℕ} (hρ : ρ < 384) (hpar : ρ % 2 = π) (hblk : ρ / 96 ≠ j)
    (hcs : centresOK j cs = true) (hes : ∀ e ∈ es, entryOK π cs e = true)
    (hkeys : strictInc (es.map (sortKey π cs)) = true) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {z : ℕ} {T : Row} (hT : countsOK (shapes π cs es z) T = true) :
    rowEval T α β ≤ load1 ρ α β z := by
  set L := es.map (spec π cs) with hL
  have hnd : L.Nodup := specs_nodup hcs hes hkeys
  have hsub : L.toFinset ⊆ family ρ := by
    intro E hE
    rw [List.mem_toFinset, hL, List.mem_map] at hE
    obtain ⟨e, he, rfl⟩ := hE
    exact spec_mem hρ hpar hblk hcs (hes e he)
  -- restrict the sum defining `Λ₁(z)` to the certified atoms
  have h1 : ∑ E ∈ L.toFinset.filter (fun E => z ∈ E.2), weight α β E ≤ load1 ρ α β z := by
    unfold load1
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub) ?_
    intro E _ _
    unfold weight
    positivity
  have h2 : ∑ E ∈ L.toFinset.filter (fun E => z ∈ E.2), weight α β E =
      ((L.filter fun E => decide (z ∈ E.2)).map (weight α β)).sum := by
    rw [← List.sum_toFinset _ (hnd.filter _), List.toFinset_filter]
    simp only [decide_eq_true_eq]
  have h3 : (L.filter fun E => decide (z ∈ E.2)) =
      (es.filter fun e => decide (z ∈ e.2)).map (spec π cs) := by
    rw [hL, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp [spec, Function.comp]
  have h4 : ((es.filter fun e => decide (z ∈ e.2)).map (spec π cs)).map (weight α β) =
      (shapes π cs es z).map (fun s => α ^ s.1 * β ^ s.2) := by
    unfold shapes
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e he
    exact weight_spec hcs (hes e (List.mem_filter.mp he).1) α β
  have h5 : shapeSum (shapes π cs es z) α β = rowEval T α β := shapeSum_eq_rowEval α β T _ hT
  unfold shapeSum at h5
  rw [h2, h3, h4, h5] at h1
  exact h1

/-- The positional loads check gives `P₀ ≤ ∏_z (1 + Λ₁(z))`. -/
theorem P0_le_prod_loads {ρ : ℕ} (hρ : ρ < 384) (hpar : ρ % 2 = π) (hblk : ρ / 96 ≠ j)
    (hcs : centresOK j cs = true) (hes : ∀ e ∈ es, entryOK π cs e = true)
    (hkeys : strictInc (es.map (sortKey π cs)) = true) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ (zs : List ℕ) (rows : List Row), loadsOK π cs es zs rows = true →
      zs.length = rows.length ∧
        P0 rows α β ≤ (zs.map fun z => 1 + load1 ρ α β z).prod
  | [], [], _ => by simp [P0]
  | [], _ :: _, h => by simp [loadsOK] at h
  | _ :: _, [], h => by simp [loadsOK] at h
  | z :: zs, T :: Ts, h => by
    simp only [loadsOK, Bool.and_eq_true] at h
    obtain ⟨hlen, ih⟩ := P0_le_prod_loads hρ hpar hblk hcs hes hkeys hα hβ zs Ts h.2
    refine ⟨by simp [hlen], ?_⟩
    have hz := load1_ge hρ hpar hblk hcs hes hkeys hα hβ h.1
    have hT := rowEval_nonneg T hα hβ
    have hP := one_le_P0 Ts hα hβ
    simp only [P0, List.map_cons, List.prod_cons] at ih hP ⊢
    exact mul_le_mul (by linarith) ih (by linarith) (by linarith)

end ZeroBlock

/-- Paper, Lemma 3 (the lower bound it needs). Let `j` be an intact block
whose target parity differs from that of `ρ`. Then `E⁰ = (N_H[w], ∅) ∈ ℬ_ρ`,
`|Z⁰| = 15`, and `Φ(E⁰) ≥ P₀⁽ᵗ⁾(α, β)` with `t = t_j`. -/
theorem zero_atom {ρ j : ℕ} (hρ : ρ < 384) (hj : j < 4) (hpar : ρ % 2 = 1 - j % 2)
    (hblk : ρ / 96 ≠ j) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ E ∈ family ρ, E.1.card = 15 ∧ E.2.card = 0 ∧ P0 (rowsOf (j % 2)) α β ≤ Phi ρ α β E := by
  have hc := zeroCheck_ok j hj
  simp only [zeroCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hcs, hes⟩, hkeys⟩, hzs⟩, hloads⟩ := hc
  set w := zeroCentre j with hw
  have hw384 : w < 384 := by
    simp only [hw, zeroCentre]; split_ifs <;> omega
  have hρw : ρ ∉ closureL w := fun h => hblk (hzs ρ h).2
  have hchk : checkAtom (ρ % 2) (closureL w) [] = true := by
    refine checkAtom_iff.mpr ⟨by simp, fun a ha hp => ?_, by simp, by simp⟩
    exact absurd (hp.trans hpar) (hzs a ha).1
  have hmem := mem_family_of_checkAtom hρ hw384 hρw hchk
  have hfilt : (closureL w).filter (fun x => decide (x % 2 ≠ ρ % 2)) = closureL w := by
    rw [List.filter_eq_self]
    intro x hx
    simpa [hpar] using (hzs x hx).1
  rw [hfilt] at hmem
  obtain ⟨hlen, hprod⟩ := P0_le_prod_loads hρ hpar hblk hcs hes hkeys hα hβ _ _ hloads
  refine ⟨_, hmem, ?_, by simp, ?_⟩
  · rw [List.toFinset_card_of_nodup (closureL_nodup w), hlen, rowsOf_length]
  · unfold Phi
    simp only [List.toFinset_nil, Finset.prod_empty, mul_one]
    rw [List.prod_toFinset _ (closureL_nodup w)]
    exact hprod

/-! ## The pure-positive atom (paper, Lemma 2) -/

/-- The centre `62 + t` of `D⁺`. -/
def posCentre (j : ℕ) : ℕ := 96 * j + 62 + j % 2

/-- `R⁺ = {31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61} + t` in block `j`. -/
def posR (j : ℕ) : List ℕ := [31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61].map (· + (96 * j + j % 2))

/-- The closures `D_u`, `u ∈ D_r`, are 15 distinct sets of 15 vertices, each
containing `r` and avoiding parity `π`. -/
def fillerOK (π r : ℕ) : Bool :=
  decide ((closureL r).length = 15) && decide (((closureL r).map closureL).Nodup) &&
    (closureL r).all fun u => decide (u < 384) && decide ((closureL u).length = 15) &&
      decide (r ∈ closureL u) && (closureL u).all fun x => decide (x % 2 ≠ π)

/-- The full positive-block check for block `j` and roots of parity `j % 2`. -/
def posCheck (j : ℕ) : Bool :=
  (closureL (posCentre j)).all (fun x => decide (x / 96 = j) && decide (x % 2 = j % 2)) &&
    checkAtom (j % 2) (closureL (posCentre j)) (posR j) && strictInc (posR j) &&
    (posR j).all (fillerOK (j % 2))

theorem posCheck0 : posCheck 0 = true := by decide +kernel
theorem posCheck1 : posCheck 1 = true := by decide +kernel
theorem posCheck2 : posCheck 2 = true := by decide +kernel
theorem posCheck3 : posCheck 3 = true := by decide +kernel

theorem posCheck_ok : ∀ j < 4, posCheck j = true
  | 0, _ => posCheck0
  | 1, _ => posCheck1
  | 2, _ => posCheck2
  | 3, _ => posCheck3

/-- `Λ₀(r) ≥ 15 α¹⁵` from the 15 filler atoms `(D_u, ∅)`, `u ∈ D_r`. -/
theorem load0_ge {ρ r : ℕ} (hρ : ρ < 384) (hf : fillerOK (ρ % 2) r = true) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : 15 * α ^ 15 ≤ load0 ρ α β r := by
  simp only [fillerOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hlen, hnd⟩, hu⟩ := hf
  -- the filler atom of `u`
  let atomOf : ℕ → Atom := fun u => ((closureL u).toFinset, ∅)
  have hfilt : ∀ u ∈ closureL r,
      (closureL u).filter (fun x => decide (x % 2 ≠ ρ % 2)) = closureL u := by
    intro u hu'
    rw [List.filter_eq_self]
    intro x hx
    simpa using (hu u hu').2 x hx
  have hmem : ∀ u ∈ closureL r, atomOf u ∈ family ρ := by
    intro u hu'
    obtain ⟨⟨⟨hu384, -⟩, -⟩, hpar⟩ := hu u hu'
    have hρu : ρ ∉ closureL u := fun h => hpar ρ h rfl
    have hchk : checkAtom (ρ % 2) (closureL u) [] = true :=
      checkAtom_iff.mpr ⟨by simp, fun a ha hp => absurd hp (hpar a ha), by simp, by simp⟩
    have := mem_family_of_checkAtom hρ hu384 hρu hchk
    rw [hfilt u hu'] at this
    exact this
  have hnd' : ((closureL r).map atomOf).Nodup := by
    have e : (closureL r).map atomOf =
        ((closureL r).map closureL).map (fun D => (D.toFinset, (∅ : Finset ℕ))) := by
      rw [List.map_map]; rfl
    rw [e]
    refine hnd.map_on fun D hD D' hD' hDD' => ?_
    rw [List.mem_map] at hD hD'
    obtain ⟨u, -, rfl⟩ := hD
    obtain ⟨u', -, rfl⟩ := hD'
    exact closureL_eq_of_toFinset_eq (congrArg Prod.fst hDD')
  have hsub : ((closureL r).map atomOf).toFinset ⊆ (family ρ).filter (fun E => r ∈ E.1) := by
    intro E hE
    rw [List.mem_toFinset, List.mem_map] at hE
    obtain ⟨u, hu', rfl⟩ := hE
    rw [Finset.mem_filter]
    exact ⟨hmem u hu', List.mem_toFinset.mpr (hu u hu').1.2⟩
  have hsum : ∑ E ∈ ((closureL r).map atomOf).toFinset, weight α β E = 15 * α ^ 15 := by
    rw [List.sum_toFinset _ hnd', List.map_map]
    have : ∀ u ∈ closureL r, (weight α β ∘ atomOf) u = α ^ 15 := by
      intro u hu'
      simp only [Function.comp, atomOf, weight, Finset.card_empty, pow_zero, mul_one]
      rw [List.toFinset_card_of_nodup (closureL_nodup u), (hu u hu').1.1.2]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, hlen, nsmul_eq_mul]
    norm_num
  unfold load0
  rw [← hsum]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro E _ _
  unfold weight
  positivity

/-- Paper, Lemma 2 (the lower bound it needs). Let `j` be an intact block
whose target parity equals that of `ρ`. Then `E⁺ = (∅, R⁺) ∈ ℬ_ρ`,
`|R⁺| = 11`, and `Φ(E⁺) ≥ (1 + 15α¹⁵)¹¹`. -/
theorem pos_atom {ρ j : ℕ} (hρ : ρ < 384) (hj : j < 4) (hpar : ρ % 2 = j % 2)
    (hblk : ρ / 96 ≠ j) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ E ∈ family ρ, E.1.card = 0 ∧ E.2.card = 11 ∧ (1 + 15 * α ^ 15) ^ 11 ≤ Phi ρ α β E := by
  have hc := posCheck_ok j hj
  simp only [posCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, hchk⟩, hinc⟩, hfill⟩ := hc
  set v := posCentre j with hv
  have hv384 : v < 384 := by simp only [hv, posCentre]; omega
  have hρv : ρ ∉ closureL v := fun h => hblk (hD ρ h).1
  rw [← hpar] at hchk
  have hmem := mem_family_of_checkAtom hρ hv384 hρv hchk
  have hfilt : (closureL v).filter (fun x => decide (x % 2 ≠ ρ % 2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa [hpar] using (hD x hx).2
  rw [hfilt] at hmem
  have hRnd := strictInc_nodup hinc
  refine ⟨_, hmem, by simp, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hRnd]; rfl
  · unfold Phi
    simp only [List.toFinset_nil, Finset.prod_empty, one_mul]
    calc (1 + 15 * α ^ 15) ^ 11 = ∏ _r ∈ (posR j).toFinset, (1 + 15 * α ^ 15) := by
          rw [Finset.prod_const, List.toFinset_card_of_nodup hRnd]; rfl
      _ ≤ ∏ r ∈ (posR j).toFinset, (1 + load0 ρ α β r) := by
          apply Finset.prod_le_prod₀
          · intro r _; positivity
          · intro r hr
            have := load0_ge hρ (hpar ▸ hfill r (List.mem_toFinset.mp hr)) hα hβ
            linarith

/-! ## Sanity checks on the graph

These facts are not used in the proof. They confirm that `green` encodes the
graph of Section 3: a 14-regular simple graph on `V`, edge-disjoint from the
red cycle `C`, so `G = C ∪ H` is 16-regular with Hamilton cycle `C`. -/

/-- The red successor of each vertex is never a green neighbour, in either direction. -/
def redFreeCheck : Bool :=
  (List.range 384).all fun x => !green x ((x + 1) % 384) && !green ((x + 1) % 384) x

/-- Green adjacency is symmetric and loopless on `V`, and every vertex has 14 green neighbours. -/
def simpleRegularCheck : Bool :=
  (List.range 384).all fun x => !green x x && ((List.range 384).filter (green x)).length == 14 &&
    (List.range 384).all fun y => green x y == green y x

theorem redFreeCheck_ok : redFreeCheck = true := by decide +kernel
theorem simpleRegularCheck_ok : simpleRegularCheck = true := by decide +kernel

theorem green_lt {x y : ℕ} (h : green x y = true) : x < 384 ∧ y < 384 := by
  simp only [green, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- `H` is symmetric. -/
theorem green_symm (x y : ℕ) : green x y = green y x := by
  by_cases hx : x < 384
  · by_cases hy : y < 384
    · have := simpleRegularCheck_ok
      simp only [simpleRegularCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        beq_iff_eq] at this
      exact (this x hx).2 y hy
    · rw [Bool.eq_iff_iff]
      exact ⟨fun h => absurd (green_lt h).2 hy, fun h => absurd (green_lt h).1 hy⟩
  · rw [Bool.eq_iff_iff]
    exact ⟨fun h => absurd (green_lt h).1 hx, fun h => absurd (green_lt h).2 hx⟩

/-- `H` has no loops. -/
theorem green_irrefl (x : ℕ) : green x x = false := by
  by_cases hx : x < 384
  · have := simpleRegularCheck_ok
    simp only [simpleRegularCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at this
    exact (this x hx).1.1
  · cases h : green x x
    · rfl
    · exact absurd (green_lt h).1 hx

/-- `H` is 14-regular. -/
theorem green_degree {x : ℕ} (hx : x < 384) : (V.filter fun y => green x y = true).card = 14 := by
  have := simpleRegularCheck_ok
  simp only [simpleRegularCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at this
  have hl := (this x hx).1.2
  have e : (V.filter fun y => green x y = true) = ((List.range 384).filter (green x)).toFinset := by
    ext y; simp [V]
  rw [e, List.toFinset_card_of_nodup (List.nodup_range.filter _), hl]

/-- No green edge is red. -/
theorem green_not_red {x y : ℕ} (h : green x y = true) : ¬ red x y := by
  have hc := redFreeCheck_ok
  simp only [redFreeCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨hx, hy⟩ := green_lt h
  rintro (rfl | rfl)
  · rw [(hc x hx).1] at h; exact absurd h (by decide)
  · rw [(hc y hy).2] at h; exact absurd h (by decide)

end TwoAtom
