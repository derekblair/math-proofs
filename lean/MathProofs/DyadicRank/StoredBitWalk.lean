import MathProofs.DyadicRank.StoredBitLinks
import MathProofs.DyadicRank.StoredBitValid

/-! Metered playback uses only the image and the head link. The list
of reference records occurs in the proofs, never in the reverse loop. -/
namespace DyadicRank.StoredBit.Heap
open StoredUniform
variable {K : Type} [CommRing K]

def walk (h : Image K) : ℕ → Option ℕ → (ℕ → K) → (ℕ → K) × ℕ
  | 0, _, g => (g, 0)
  | _ + 1, none, g => (g, 0)
  | fuel + 1, some j, g =>
    let u := h.read j
    let r : Record K := ⟨j, u.x, u.y, u.coeff⟩
    let z := walk h fuel u.prev (pull h.val g r)
    (z.1, access u.coeff + z.2)

theorem walk_spec (h : Image K) {j : Option ℕ} {rs : List (Record K)}
    (hl : Links h.read j rs) (g : ℕ → K) :
    let z := walk h rs.length j g
    z.1 = sweep h.val rs g ∧ z.2 + 1 = reverseAccesses rs := by
  induction rs generalizing j g with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    rw [Links] at hl
    obtain ⟨rfl, prev, he, ht⟩ := hl
    obtain ⟨hv, hc⟩ := ih ht (pull h.val g r)
    simp only [List.length_cons, walk, he, sweep, reverseAccesses, Nat.add_assoc, hv, hc]
    constructor <;> trivial

def backward (h : Image K) (fuel k : ℕ) :=
  let z := walk h fuel h.top (seed k K)
  (z.1, z.2 + 1)

theorem backward_spec (base : ℕ) (v : ℕ → K) (as : List (Op K)) (k : ℕ) :
    let h := emit base v as
    let z := backward h as.length k
    z.1 = sweep h.val (records base v as) (seed k K) ∧
    z.2 = 1 + 9 * as.length + 2 * products (records base v as) := by
  have he := walk_spec _ (emit_links base v as) (seed k K)
  simp only [reverseAccesses_eq, record_count] at he
  exact he

theorem backward_pin {base : ℕ} {v : ℕ → K} {I : Finset ℕ} {as : List (Op K)}
    (h : Ready base v I as) {i k : ℕ} (hi : i ∈ I) (hk : k ∈ live base v I as) :
    v i * (backward (emit base v as) as.length k).1 i =
      tangent base v (fun j => if j = i then v j else 0) as k := by
  let d := fun j => if j = i then v j else 0
  have hd : ∀ j ∈ I, tangent base v d as j = if j = i then (emit base v as).val j else 0 := by
    intro j hj
    obtain ⟨-, hv, he⟩ := input_unchanged h d hj
    rw [he, hv]
  have hp := pin (emit_valid h d) hk hi hd
  rw [(input_unchanged h d hi).2.1] at hp
  rw [(backward_spec base v as k).1]
  exact hp

end DyadicRank.StoredBit.Heap
