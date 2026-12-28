import HassePackedRoute
import HasseGridSize

/-! Index a unary move, fork or drain by its number of successful
tests. The untouched words need not be unary or even nonempty. -/
namespace HasseCounting.Stack.Packed
variable {K : Type} [DecidableEq K]
set_option maxHeartbeats 800000

def pushRoute (X : K) (x : ℕ) (s : Memory K) : Route (put X true) :=
  ⟨1, marks s X (x+1), fun _ => ((), s)⟩

theorem push_valid {X : K} {x : ℕ} {s : Memory K} (hx : unpack s X = unary x) :
    (pushRoute X x s).Valid s := by
  intro L P site
  constructor
  · dsimp only [pushRoute]
    rw [unpack_marks]
    exact (Layout.putU_exact hx).trace site.placed
  · intro j lt
    change j < 1 at lt
    rw [show j = 0 by omega]
    exact .refl

def dropRoute (X : K) (x : ℕ) (s : Memory K) : Route (dropAll X) :=
  flat (dropAllCode X) x (fun i => marks s X (x-i))

theorem drop_valid {X : K} {x : ℕ} {s : Memory K} (hx : unpack s X = unary x) :
    (dropRoute X x s).Valid s := by
  unfold dropRoute
  refine flat_valid ?_ ?_ ?_
  · rw [unpack_marks, Nat.sub_zero, ← hx, Function.update_eq_self]
  · intro i lt
    rw [unpack_marks, unpack_marks, show x-i = x-(i+1)+1 by omega, unary_succ]
    simp only [dropAllCode, execute, Function.update_self, List.head?_cons, List.tail_cons,
      Function.update_idem]
  · rw [unpack_marks, Nat.sub_self, unary_zero]
    simp only [dropAllCode, execute, Function.update_self, List.head?_nil, List.tail_nil,
      Function.update_idem]

def moveRoute (X Y : K) (x y : ℕ) (s : Memory K) : Route (moveAll X Y) :=
  flat (allCode X Y) x (fun i => marks (marks s X (x-i)) Y (y+i))

theorem move_valid {X Y : K} {x y : ℕ} {s : Memory K}
    (ne : X ≠ Y) (hx : unpack s X = unary x) (hy : unpack s Y = unary y) :
    (moveRoute X Y x y s).Valid s := by
  have rev := ne.symm
  unfold moveRoute
  refine flat_valid ?_ ?_ ?_
  · rw [unpack_marks, unpack_marks, Nat.sub_zero, Nat.add_zero, ← hx, Function.update_eq_self,
      ← hy, Function.update_eq_self]
  · intro i lt
    have dec : unary (x-i) = true :: unary (x-(i+1)) := by
      rw [show x-i = x-(i+1)+1 by omega, unary_succ]
    simp only [unpack_marks, allCode, execute, Function.update_of_ne ne,
      Function.update_of_ne rev, Function.update_self, dec, List.head?_cons, List.tail_cons]
    rw [← unary_succ (y+i), Nat.add_assoc y i 1]
    congr 1
    funext k
    chain_at k [X,Y]
  · simp only [unpack_marks, allCode, execute, Function.update_of_ne ne, Function.update_self,
      Nat.sub_self, unary_zero, List.head?_nil, List.tail_nil]
    congr 1
    funext k
    chain_at k [X,Y]

def forkRoute (X T Y : K) (x y : ℕ) (s : Memory K) : Route (forkAll X T Y) :=
  flat (forkCode X T Y) x (fun i => marks (marks (marks s X (x-i)) T i) Y (y+i))

theorem fork_valid {X T Y : K} {x y : ℕ} {s : Memory K}
    (ne : [X,Y,T].Nodup) (hx : unpack s X = unary x) (hy : unpack s Y = unary y)
    (ht : unpack s T = []) : (forkRoute X T Y x y s).Valid s := by
  nodup_ne ne
  unfold forkRoute
  refine flat_valid ?_ ?_ ?_
  · simp only [unpack_marks, Nat.sub_zero, Nat.add_zero, unary_zero, ← hx, ← hy, ← ht,
      Function.update_eq_self]
  · intro i lt
    have dec : unary (x-i) = true :: unary (x-(i+1)) := by
      rw [show x-i = x-(i+1)+1 by omega, unary_succ]
    simp only [unpack_marks, forkCode, execute, Function.update_of_ne (show X ≠ Y by assumption),
      Function.update_of_ne (show X ≠ T by assumption), Function.update_of_ne (show T ≠ X by assumption),
      Function.update_of_ne (show T ≠ Y by assumption), Function.update_of_ne (show Y ≠ X by assumption),
      Function.update_of_ne (show Y ≠ T by assumption), Function.update_self,
      dec, List.head?_cons, List.tail_cons]
    rw [← unary_succ i, ← unary_succ (y+i), Nat.add_assoc y i 1]
    congr 1
    funext k
    chain_at k [X,T,Y]
  · simp only [unpack_marks, forkCode, execute, Function.update_of_ne (show X ≠ Y by assumption),
      Function.update_of_ne (show X ≠ T by assumption), Function.update_self,
      Nat.sub_self, unary_zero, List.head?_nil, List.tail_nil]
    congr 1
    funext k
    chain_at k [X,T,Y]

end HasseCounting.Stack.Packed
