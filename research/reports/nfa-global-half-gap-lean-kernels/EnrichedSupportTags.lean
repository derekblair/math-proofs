import BufferedGrowth
import Mathlib.Data.ZMod.Basic

namespace EnrichedSupportTags
open WeightedBlockWords WeightedBlockPathTransport GlobalGapShortening
open BufferedGrowth GlobalGapWords GlobalGapPump

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

abbrev Tag (Q : Type*) (period : ℕ) :=
  Support Q × Multiplicative (ZMod period)

def enriched (δ : A → Matrix Q Q ℕ) (period : ℕ) (w : List A) : Tag Q period :=
  (supportTag δ w, Multiplicative.ofAdd (w.length : ZMod period))

theorem enriched_append (δ : A → Matrix Q Q ℕ) (period : ℕ) (u v : List A) :
    enriched δ period (u++v)=enriched δ period u*enriched δ period v := by
  apply Prod.ext
  · exact tag_append _ _ _
  · change Multiplicative.ofAdd (((u++v).length : ℕ) : ZMod period) =
      Multiplicative.ofAdd ((u.length : ZMod period)+(v.length : ZMod period))
    rw [List.length_append,Nat.cast_add]

theorem enriched_eq_alphabet_tag (δ : A → Matrix Q Q ℕ) (period : ℕ) (w : List A) :
    enriched δ period w = tag (fun a => enriched δ period [a]) w := by
  induction w with
  | nil =>
    apply Prod.ext
    · rfl
    · change Multiplicative.ofAdd ((0:ℕ):ZMod period)=Multiplicative.ofAdd 0
      simp
  | cons a w ih =>
    change enriched δ period ([a]++w) = _
    rw [enriched_append,ih]
    rfl

theorem equal_enriched_iff (δ : A → Matrix Q Q ℕ) (period : ℕ) (u v : List A) :
    enriched δ period u=enriched δ period v ↔
      supportTag δ u=supportTag δ v ∧ u.length≡v.length [MOD period] := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,(ZMod.natCast_eq_natCast_iff _ _ _).mp
      (congrArg (fun t => Multiplicative.toAdd t.2) h)⟩
  · rintro ⟨hs,hl⟩
    refine Prod.ext hs ?_
    exact congrArg Multiplicative.ofAdd ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hl)

theorem idempotent_length (δ : A → Matrix Q Q ℕ) (period : ℕ) (w : List A)
    (h : enriched δ period w*enriched δ period w=enriched δ period w) :
    period ∣ w.length := by
  have hh := congrArg (fun t => Multiplicative.toAdd t.2) h
  change (w.length : ZMod period)+(w.length : ZMod period)=(w.length : ZMod period) at hh
  have hz : (w.length : ZMod period)=0 := add_left_cancel
    (hh.trans (add_zero (w.length : ZMod period)).symm)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

theorem equal_enriched_preserves_support (δ : A → Matrix Q Q ℕ) (period : ℕ)
    (u v : List A) (h : enriched δ period u=enriched δ period v) (p q : Q) :
    (0 < word δ u p q ↔ 0 < word δ v p q) :=
  Support.same_ofMatrix
    ((supportTag_eq δ u).symm.trans ((congrArg Prod.fst h).trans (supportTag_eq δ v))) p q

/-- Actual uniformly pumped word has exactly the unpumped enriched tag,
hence both the literal length residue and the ordinary support. -/
theorem uniform_enriched (δ : A → Matrix Q Q ℕ) (period : ℕ)
    (l b v r : List A) (n z : ℕ) (hz : 0 < z)
    (hee : enriched δ period b*enriched δ period b=enriched δ period b)
    (hve : enriched δ period v*enriched δ period b=enriched δ period v)
    (hle : enriched δ period l*enriched δ period b=enriched δ period l)
    (hlv : enriched δ period l*enriched δ period v=enriched δ period l) :
    enriched δ period (literal l b v r (fun _ : Fin (n+1) => z)) =
      enriched δ period (l++b++r) := by
  let f := fun a => enriched δ period [a]
  have hrep (w : List A) : enriched δ period w=tag f w := enriched_eq_alphabet_tag δ period w
  have h := uniform_literal_tag f l b v r n z hz (by simpa only [← hrep] using hee)
  simp only [← hrep] at h
  rw [h,total_support _ _ _ _ hve hle hlv,enriched_append,enriched_append]

theorem uniform_modEq (δ : A → Matrix Q Q ℕ) (period : ℕ)
    (l b v r : List A) (n z : ℕ) (hz : 0 < z)
    (hee : enriched δ period b*enriched δ period b=enriched δ period b)
    (hve : enriched δ period v*enriched δ period b=enriched δ period v)
    (hle : enriched δ period l*enriched δ period b=enriched δ period l)
    (hlv : enriched δ period l*enriched δ period v=enriched δ period l) :
    (literal l b v r (fun _ : Fin (n+1) => z)).length ≡ (l++b++r).length [MOD period] :=
  ((equal_enriched_iff δ period _ _).mp
    (uniform_enriched δ period l b v r n z hz hee hve hle hlv)).2

/-- Length alone is stable for arbitrary exponents and any number of
blocks, using only the two idempotence-derived divisibilities. -/
theorem buffered_modEq_of_idempotent (δ : A → Matrix Q Q ℕ) (period : ℕ)
    (l b v r : List A) (xs : List ℕ)
    (hb : enriched δ period b*enriched δ period b=enriched δ period b)
    (hv : enriched δ period v*enriched δ period v=enriched δ period v) :
    (buffered l b v r xs).length ≡ (l++b++r).length [MOD period] := by
  have hB : (b.length : ZMod period)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (idempotent_length δ period b hb)
  have hV : (v.length : ZMod period)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (idempotent_length δ period v hv)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [buffered_length]
  simp only [List.length_append,Nat.cast_add,Nat.cast_mul,hB,hV,mul_zero,add_zero]

/-- Unchanged enriched tag for any nonempty positive block profile. -/
theorem buffered_enriched (δ : A → Matrix Q Q ℕ) (period : ℕ)
    (l b v r : List A) (x : ℕ) (xs : List ℕ)
    (hee : enriched δ period b*enriched δ period b=enriched δ period b)
    (hve : enriched δ period v*enriched δ period b=enriched δ period v)
    (hle : enriched δ period l*enriched δ period b=enriched δ period l)
    (hlv : enriched δ period l*enriched δ period v=enriched δ period l) :
    enriched δ period (buffered l b v r (x::xs)) = enriched δ period (l++b++r) := by
  let f := fun a => enriched δ period [a]
  have hrep (w : List A) : enriched δ period w=tag f w := enriched_eq_alphabet_tag δ period w
  have h := buffered_tag f l b v r x xs
    (by simpa only [← hrep] using hee)
    (by simpa only [← hrep] using hve)
    (by simpa only [← hrep] using hle)
    (by simpa only [← hrep] using hlv)
  simp only [← hrep] at h
  rwa [enriched_append,enriched_append]

noncomputable instance tagFinite (period : ℕ) [NeZero period] : Fintype (Tag Q period) :=
  inferInstanceAs (Fintype (Support Q × Multiplicative (ZMod period)))

#print axioms buffered_modEq_of_idempotent
#print axioms buffered_enriched
#print axioms enriched_append
#print axioms idempotent_length
#print axioms equal_enriched_preserves_support
#print axioms uniform_enriched
#print axioms uniform_modEq
end EnrichedSupportTags
