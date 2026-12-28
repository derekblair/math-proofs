import HasseRowWords
import HasseProductRoute

/-! The action list of a packed unary product has constant rows.
The saved counter is restored only after the extra empty test. -/
namespace HasseCounting.Stack.Packed
open Replay.Actions
set_option maxHeartbeats 1800000

def copyWords (n : ℕ) := runWords n 199 ++ runWords n 39

def twiceWords (n : ℕ) := copyWords n ++ (copyWords n ++ runWords n 7)

def productWords (x y : ℕ) := (turns x (39 :: copyWords y) ++ [5]) ++ runWords x 39

variable {K : Type} [DecidableEq K]

theorem copy_words {X Y T : K} (ne : [X,Y,T].Nodup) (x y : ℕ) (s : Memory K) :
    (copyRoute X Y T x y s).Spells (copyWords x) := by
  nodup_ne ne
  have fork := fork_words (X := X) (T := T) (Y := Y) (by assumption) (by assumption) x y s
  have move := move_words (X := T) (Y := X) (by assumption) x 0 (forkRoute X T Y x y s).finish
  exact (fork.join move).repack (n := 2*x+2)
    (by change (x+1)+(x+1) = 2*x+2; omega) (marks s Y (x+y))

theorem twice_words {X Y T : K} (ne : [X,Y,T].Nodup) (x : ℕ) (s : Memory K) :
    (twiceRoute X Y T x s).Spells (twiceWords x) := by
  let a := copyRoute X Y T x 0 s
  let b := copyRoute Y X T x x a.finish
  have first := copy_words ne x 0 s
  nodup_ne ne
  have second := copy_words (X := Y) (Y := X) (T := T) (by nodup_intro) x x a.finish
  have last := drop_words Y x b.finish
  exact (first.join (second.join last)).repack (n := Layout.dblCost x) rfl (marks s X (2*x))

theorem product_words {X S Y Z T : K} (ne : [X,S,Y,Z,T].Nodup) (x y z : ℕ) (s : Memory K) :
    (productRoute X S Y Z T x y z s).Spells (productWords x y) := by
  nodup_ne ne
  have rows : (productRows X S Y Z T x y z s).Spells (turns x (39 :: copyWords y) ++ [5]) := by
    unfold productRows
    refine row_words ?_ ?_ ?_
    · simp only [copyWords,runWords,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil]
      omega
    · intro i _
      simp only [stamp,timesCode,actions,rowHead,unpack_marks,
        Function.update_of_ne (show X ≠ Z by assumption),
        Function.update_of_ne (show X ≠ S by assumption),Function.update_self]
      cases (x-i) <;> rfl
    · intro i _
      exact copy_words (X := Y) (Y := Z) (T := T) (by nodup_intro) y (i*y+z) _
  have restore := move_words (X := S) (Y := X) (by assumption) x 0
    (productRows X S Y Z T x y z s).finish
  exact (rows.join restore).repack (n := Layout.mulUCost x y)
    (by change x*(2*y+2+1)+1+(x+1) = x*(2*y+2+1)+x+2; omega) (marks s Z (x*y+z))

end HasseCounting.Stack.Packed
