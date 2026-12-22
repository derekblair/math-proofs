import MathProofs.PolyspacePoset.MatchLoad

/-! Recover the price statistics by counting the appropriate
records. A double link is a pair with both endpoints paired.
The mixed count is the difference from the total link count. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

def pairedKey (i : ℕ) := decide (0 < sideR i)
def doubleKey (i : ℕ) := pairedKey i && (pairedKey (sideL i) && pairedKey (sideR i))

variable {α : Type}

theorem paired_key (e : Keying α) (c : Component α) :
    pairedKey (e.up.code c) = isPair c := by
  cases c <;> simp [pairedKey,Keying.up,recordOf,isPair,e.pos]

theorem count_pairs (e : Keying α) (cs : List (Component α)) :
    ((cs.map e.up.code).filter pairedKey).length = pairs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filter_cons,paired_key]
    cases c <;> simp [isPair,pairs,ih]

theorem count_doubles (e : Keying α) (cs : List (Component (Component α))) :
    ((cs.map e.up.up.code).filter doubleKey).length = doubleLinks cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filter_cons]
    have test : doubleKey (e.up.up.code c) = match c with
        | .single _ => false
        | .pair x y => isPair x && isPair y := by
      unfold doubleKey
      rw [paired_key]
      cases c with
      | single => rfl
      | pair x y =>
        change (true && (pairedKey (sideL (joint (e.up.code x) (e.up.code y))) &&
          pairedKey (sideR (joint (e.up.code x) (e.up.code y))))) = _
        rw [left_joint,right_joint,paired_key,paired_key,Bool.true_and]
    rw [test]
    cases c with
    | single => exact ih
    | pair x y =>
      simp only [doubleLinks]
      split <;> simp_all

variable {X : Type} {W : Scope X}

theorem pair_test (W : Scope X) : Tests W (fun _ => pairedKey) :=
  fun _ _ m => m.right.test

theorem double_test (W : Scope X) : Tests W (fun _ => doubleKey) :=
  fun _ _ m => m.right.test.and (m.left.right.test.and m.right.right.test)

end PolyspacePoset.Store.Physical.Builder
