import MathProofs.HasseJump.BagLeafSlackWords
import MathProofs.HasseJump.BagLeafShape

/-! # Shortening an outgoing group over a sparse alphabet

Keep the front group exposed so a unary step needs no parsing. Shorten
in ranks even when the two permitted intervals overlap. Comparisons
go both ways on the whole target, with the same ordered descendants.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Profile

variable {a r n K : ℕ} {w : List ℕ} {C : Area n} {s t : Target n}

def compress (a r : ℕ) (w : List ℕ) :=
  (reduce (w.map (encode a r))).map (decode a r)

theorem compress_spec (ne : w ≠ []) (cap : ∀ x ∈ w, x ∈ loads a r) :
    compress a r w ∈ sparse a r ∧ Below w (compress a r w) ∧ Below (compress a r w) w := by
  have back : (w.map (encode a r)).map (decode a r) = w := by
    rw [List.map_map]
    exact List.map_congr_left (fun x m => (encode_spec (cap x m)).2) |>.trans (List.map_id _)
  have m : reduce (w.map (encode a r)) ∈ words (lastRank a r) := by
    refine reduce_mem (w := w.map (encode a r)) (by simpa using ne) ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (encode_spec (cap i hi)).1
  obtain ⟨⟨up,down⟩,_⟩ := reduce_spec (w.map (encode a r))
  refine ⟨mem_image.mpr ⟨_,m,rfl⟩,?_,?_⟩
  · simpa only [back,compress] using decoded_below a r up
  simpa only [back,compress] using decoded_below a r down

/-- The two saved descendants already have their own shortened words. -/
inductive Head (n : ℕ) where
  | tip (mask : Area n) (load : ℕ)
  | fork (mask : Area n) (word : List ℕ) (left right : Target n)
  deriving DecidableEq

def Head.target : Head n → Target n
  | .tip D i => .tip D i
  | .fork D u l b => segment D l b u

def Head.ready (a K : ℕ) : Head n → Prop
  | .tip D i => D.card ≤ K ∧ i ∈ loads a (K-D.card)
  | .fork D u _ _ => D.card ≤ K ∧ u ∈ sparse a (K-D.card)

def Head.shorten (a K : ℕ) (C : Area n) (w : List ℕ) (s t : Target n) : Head n :=
  .fork C (compress a (K-C.card) w) s t

theorem Head.shorten_spec (small : C.card ≤ K) (ne : w ≠ [])
    (cap : ∀ x ∈ w, x ∈ loads a (K-C.card)) :
    (Head.shorten a K C w s t).ready a K ∧
      Raises (segment C s t w) (Head.shorten a K C w s t).target ∧
      Raises (Head.shorten a K C w s t).target (segment C s t w) := by
  obtain ⟨m,up,down⟩ := compress_spec ne cap
  exact ⟨⟨small,m⟩,segment_le (.refl _) (.refl _) up ne,
    segment_le (.refl _) (.refl _) down (mem_sparse.mp m).1⟩

/-- Prepend only on a unary edge retaining a nonterminal with this mask. -/
def Head.unary (a K : ℕ) (C : Area n) (i : ℕ) (x : Head n) : Head n :=
  let start := Head.fork C [i] x.target (.tip ∅ 0)
  match x with
  | .tip _ _ => start
  | .fork D u l b => if C = D then Head.shorten a K C (i :: u) l b else start

theorem singleton_mem {i : ℕ} (m : i ∈ loads a r) : [i] ∈ sparse a r := by
  refine mem_sparse.mpr ⟨by simp,?_,by simpa using m⟩
  constructor
  · intro i h
    simp at h
  intro i j far h
  change j < 1 at h
  omega

theorem Head.unary_spec {x : Head n} {i : ℕ} (small : C.card ≤ K)
    (m : i ∈ loads a (K-C.card)) (ok : x.ready a K) :
    (Head.unary a K C i x).ready a K ∧
      Raises (.fork C i x.target (.tip ∅ 0)) (Head.unary a K C i x).target ∧
      Raises (Head.unary a K C i x).target (.fork C i x.target (.tip ∅ 0)) := by
  cases x with
  | tip => exact ⟨⟨small,singleton_mem m⟩,.refl _,.refl _⟩
  | fork D u l b =>
    by_cases eq : C = D
    · subst D
      obtain ⟨ne,_,cap⟩ := mem_sparse.mp ok.2
      have h := Head.shorten_spec (s := l) (t := b) (a := a) small (by simp : i :: u ≠ [])
        (List.forall_mem_cons.mpr ⟨m,cap⟩)
      simp only [Head.unary,if_pos (rfl : C = C)]
      cases u with
      | nil => exact (ne rfl).elim
      | cons => exact h
    simp only [Head.unary,if_neg eq]
    exact ⟨⟨small,singleton_mem m⟩,.refl _,.refl _⟩

end HasseJump.Frontier.Detour.Leaf.Port.Slack
