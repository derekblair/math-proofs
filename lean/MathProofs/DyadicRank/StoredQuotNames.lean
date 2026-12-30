import MathProofs.DyadicRank.MomentTwinMinimum

/-! Keep both support dictionaries outside the lookup loop. Store the
result of each variable-length lookup under a fixed-width vertex key. -/
namespace DyadicRank.StoredQuot
open MomentTwin
open Route (Input Trie fetch write)
variable {n : ℕ}

def turn (N : Input n) : Input n :=
  let b := Sieve.Pinned.Discovery.prepare N
  let t := scatterRows b.1 (List.finRange n)
  column t.1

def cache (f : Fin n → Fin n) : List (Fin n) → Trie (Fin n)
  | [] => .nil
  | x::xs => (write (cache f xs) x (f x)).1

theorem cache_hit (f : Fin n → Fin n) (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) :
    (fetch (cache f xs) x).1 = some (f x) := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [cache,Route.fetch_write]
    split
    next h => rw [h]
    next h => exact ih ((List.mem_cons.mp hx).resolve_left h)

def index (A : Input n) : Fin n → Fin n :=
  let t := dictionary A (List.finRange n)
  let s := cache (fun x => (Dict.lookup (code (A x)) t.1).1.getD x) (List.finRange n)
  fun x => (fetch s x).1.getD x

theorem index_eq (A : Input n) : index A = names A := by
  funext x
  change (fetch (cache (names A) (List.finRange n)) x).1.getD x = _
  rw [cache_hit _ _ x (List.mem_finRange x)]
  rfl

def labels (N : Input n) : Maps n :=
  let V := turn N
  ⟨index (turn V),index V⟩

theorem labels_eq (N : Input n) : labels N = canonical N := by
  dsimp only [labels]
  rw [index_eq,index_eq]
  rfl

theorem stable (N : Input n) :
    (∀ x, (labels N).left ((labels N).left x) = (labels N).left x) ∧
      (∀ y, (labels N).right ((labels N).right y) = (labels N).right y) := by
  rw [labels_eq]
  exact ⟨fun x => ((canonical_left N x _).mpr ((canonical_valid N).1 x)).symm,
    fun y => ((canonical_right N y _).mpr ((canonical_valid N).2 y)).symm⟩

end DyadicRank.StoredQuot
