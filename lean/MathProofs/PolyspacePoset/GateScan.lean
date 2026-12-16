import MathProofs.PolyspacePoset.EndpointScan

/-! Exact Boolean tests on the stored keys, including the
default for a missing upper endpoint and the zero lower factor. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

def isHigh (b : ℕ) := decide (0 < sideL b)
def nonzeroAt (r : ℕ → ℕ → Bool) (c : List ℕ) (b : ℕ) :=
  isHigh b || c.any (fun i => r i (sideR b))
def defaultAt (r : ℕ → ℕ → Bool) (c : List ℕ) (b : ℕ) :=
  c.any (r (sideL (sideR b))) || isHigh b
def reachedAt (r : ℕ → ℕ → Bool) (c s : List ℕ) (b : ℕ) :=
  if isHigh b then metUpper r c s (sideR b) else !missingLower r c s (sideR b)
def firstAt (r : ℕ → ℕ → Bool) (c s : List ℕ) (x b : ℕ) :=
  let u := sideL (sideR b)
  let l := sideR (sideR b)
  if (hasLabel c x && r u x) && !metUpper r c s u then
    (!missingLower r c s l) == isHigh b else true

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
  {r : ℕ → ℕ → Bool} {e : Keying α}
  (ok : ∀ i j, r (e.code i) (e.code j) = true ↔ i < j)
  (c s : List α)

include ok

theorem nonzero_at (b : Site α) :
    nonzeroAt r (c.map e.code) (siteKey e b) = Volume.nonzero (endpointAt c.toFinset b) := by
  rcases b with ⟨_|_,a⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp [nonzeroAt,siteKey,isHigh,endpointAt,Volume.nonzero,predSet,ok]

theorem default_at (b : Door α) :
    defaultAt r (c.map e.code) (doorKey e b) = defaultTest (gateAt c.toFinset b) := by
  rcases b with ⟨_|_,a,z⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp [defaultAt,doorKey,isHigh,gateAt,defaultTest,← no_successor ok]

theorem reached_at (b : Site α) :
    reachedAt r (c.map e.code) (s.map e.code) (siteKey e b) =
      Volume.reached s.toFinset (endpointAt c.toFinset b) := by
  rcases b with ⟨_|_,a⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp [reachedAt,siteKey,isHigh,endpointAt,Volume.reached,← met_upper ok,← missing_lower ok]

theorem first_at (x : α) (b : Door α) :
    firstAt r (c.map e.code) (s.map e.code) (e.code x) (doorKey e b) =
      firstTest s.toFinset x (gateAt c.toFinset b) := by
  rcases b with ⟨w,a,z⟩
  have h : (!missingLower r (c.map e.code) (s.map e.code) (e.code z)) =
      decide (predSet c.toFinset z ⊆ s.toFinset) :=
    Bool.eq_iff_iff.mpr (by simp [missing_lower ok])
  have a₁ : (x ∈ succSet c.toFinset a) ↔ (x ∈ c ∧ a < x) := by simp [succSet]
  simp only [firstAt,doorKey,left_joint,right_joint,isHigh,Bool.and_eq_true,
    Bool.not_eq_true',has_key,ok,met_upper ok,h,firstTest,gateAt,a₁]
  cases w <;> rfl

end PolyspacePoset.Store.Physical.Builder
