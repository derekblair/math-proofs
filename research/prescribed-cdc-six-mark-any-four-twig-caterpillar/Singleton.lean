import Lean
namespace RootedCutProjection

structure Pins where
  off : Nat
  on : Nat
  deriving DecidableEq

def fork (a b : Pins) : Pins :=
  ⟨min 4 (min (a.off+b.off) (1+a.on+b.on)),
   min 4 (min (a.on+b.on) (1+a.off+b.off))⟩

def mono (b : Bool) : Pins := if b then ⟨1,0⟩ else ⟨0,1⟩
def Cut (α : Type) := α → Pins

def proj (keep : β → α) (c : Cut α) : Cut β := c ∘ keep

def rest (c : Cut α) (g : α → Bool) : Cut α :=
  fun m => fork (c m) (mono (g m))

theorem fork_pointwise (keep : β → α) (a b : Cut α) :
    proj keep (fun m => fork (a m) (b m)) =
      fun m => fork ((proj keep a) m) ((proj keep b) m) := rfl

theorem one_mono (keep : β → α) (a : Cut α) (mask : α → Bool) :
    proj keep (rest a mask) = rest (proj keep a) (mask ∘ keep) := rfl

def allMono (start : Cut α) (word : List (α → Bool)) : Cut α :=
  word.foldl rest start

theorem arbitrary_mono (keep : β → α) (start : Cut α)
    (word : List (α → Bool)) :
    proj keep (allMono start word) =
      allMono (proj keep start) (word.map (· ∘ keep)) := by
  induction word generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change proj keep (allMono (rest start x) xs) =
      allMono (rest (proj keep start) (x ∘ keep)) (xs.map (· ∘ keep))
    rw [ih, one_mono]

#print axioms RootedCutProjection.arbitrary_mono
end RootedCutProjection
