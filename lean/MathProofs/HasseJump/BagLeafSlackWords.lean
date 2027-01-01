import MathProofs.HasseJump.BagLeafSlack
import MathProofs.HasseJump.BagLeafWords

/-! # Typical words on two ranges of loads

Remove the open gap in the alphabet before enumerating words. The
inverse map is strictly increasing even on a short interval where
the ranges overlap. All shortening comparisons can use ranks.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Profile

variable {a r i j : ℕ} {w z : List ℕ}

def lastRank (a r : ℕ) := min r (2*a+1)

def decode (a r i : ℕ) := if i ≤ a then i else i + (r-(2*a+1))

def encode (a r i : ℕ) := if i ≤ a then i else i - (r-(2*a+1))

theorem decode_strict (a r : ℕ) : StrictMono (decode a r) := by
  intro x y lt
  unfold decode
  split_ifs <;> omega

theorem decode_mem (h : i ≤ lastRank a r) : decode a r i ∈ loads a r := by
  rw [mem_loads,decode]
  unfold lastRank at h
  split <;> omega

theorem encode_spec (m : i ∈ loads a r) :
    encode a r i ≤ lastRank a r ∧ decode a r (encode a r i) = i := by
  rw [mem_loads] at m
  unfold decode encode lastRank
  split_ifs <;> omega

theorem decoded_below (a r : ℕ) (h : Below w z) :
    Below (w.map (decode a r)) (z.map (decode a r)) := by
  induction h with
  | nil => exact .nil
  | step le _ ih => exact .step ((decode_strict a r).monotone le) ih
  | left le _ ih => exact .left ((decode_strict a r).monotone le) ih
  | right le _ ih => exact .right ((decode_strict a r).monotone le) ih

theorem decode_at (a r : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map (decode a r)).getD i 0 = decode a r (w.getD i 0) := by
  induction w generalizing i with
  | nil => simp [decode]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem typical_decode (a r : ℕ) :
    Typical (w.map (decode a r)) ↔ Typical w := by
  have eq : ∀ i, (w.map (decode a r)).getD i 0 = decode a r (w.getD i 0) := decode_at a r w
  have mono := decode_strict a r
  unfold Typical
  rw [List.length_map]
  constructor
  · intro h
    constructor
    · intro i hi e
      apply h.adjacent i hi
      simp only [eq,e]
    intro i j far hj span
    apply h.span i j far hj
    intro t lo hi
    simpa only [eq,mono.le_iff_le] using span t lo hi
  intro h
  constructor
  · intro i hi
    simpa only [eq,ne_eq,mono.injective.eq_iff] using h.adjacent i hi
  intro i j far hj span
  apply h.span i j far hj
  intro t lo hi
  simpa only [eq,mono.le_iff_le] using span t lo hi

def sparse (a r : ℕ) := (words (lastRank a r)).image (List.map (decode a r))

theorem mem_sparse : w ∈ sparse a r ↔ w ≠ [] ∧ Typical w ∧ ∀ x ∈ w, x ∈ loads a r := by
  constructor
  · intro m
    obtain ⟨u,h,rfl⟩ := mem_image.mp m
    obtain ⟨ne,t,cap⟩ := mem_words.mp h
    refine ⟨by simpa using ne,(typical_decode a r).mpr t,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact decode_mem (cap i hi)
  rintro ⟨ne,t,cap⟩
  have back : (w.map (encode a r)).map (decode a r) = w := by
    rw [List.map_map]
    exact List.map_congr_left (fun x m => (encode_spec (cap x m)).2) |>.trans (List.map_id _)
  refine mem_image.mpr ⟨_,mem_words.mpr ⟨by simpa using ne,(typical_decode a r).mp ?_,?_⟩,back⟩
  · rwa [back]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (encode_spec (cap i hi)).1

theorem sparse_length (m : w ∈ sparse a r) : w.length ≤ 4*a+3 := by
  obtain ⟨u,h,rfl⟩ := mem_image.mp m
  obtain ⟨_,t,cap⟩ := mem_words.mp h
  have len := t.length_le cap
  rw [List.length_map]
  unfold lastRank at len
  omega

theorem sparse_card (a r : ℕ) :
    (sparse a r).card ≤ (2*a+2) * (2^(2*a+2) * 2^(2*a+2)) := by
  have h : lastRank a r + 1 ≤ 2*a+2 := Nat.succ_le_succ (min_le_right _ _)
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  exact card_image_le.trans ((stage_card _ _).trans (Nat.mul_le_mul h (Nat.mul_le_mul p p)))

end HasseJump.Frontier.Detour.Leaf.Port.Slack
