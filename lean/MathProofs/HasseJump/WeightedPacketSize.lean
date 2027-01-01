import MathProofs.HasseJump.WeightedProgram
import MathProofs.HasseJump.AnnotationPacketSize

/-! # Size of the program for signed optimum counts

The temporary product holds two child rows and two Boolean panels.
Only the child domains require a bound depending on the vertex count.
No scores or vertex registers occur in the numerical directory.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Sparse (Ledger)
open Sparse.Circuit (Limits literal_limits matrix pair_rows)
open SignedDecisions (clip)
open HasseTreedepth Param
open CountProgram.Guarded (strip program_size)
open Frontier.Transfer (listBudget listBudget_bound)

def scale (k n : ℕ) := 4 + (limit n k + 1) + 2^(k*k)

def capacity (k n : ℕ) :=
  let z := scale k n
  let p := 2^(k*k)
  z*z*(p*p)

def instructions (k n s : ℕ) := 2 * capacity k n * (6*s)

def budget (k n s b : ℕ) :=
  let d := s * (2*b*b+2)
  let l := instructions k n s
  (d+1) + (listBudget l (listBudget (capacity k n) (listBudget d 5 + 2*l+6)) +
    listBudget (scale k n) (l+7) + 1) + 1

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
  (xs : List V) {ks : List K} (w : V × V → ℤ) (t : Term V K)

theorem row_bound (all : ∀ i, i ∈ ks) :
    (book xs ks w t).layout.length ≤ scale (Fintype.card K) (Fintype.card V) := by
  rw [Ledger.layout_length]
  exact (rows_bound xs w t all []).trans ((Nat.le_add_left _ 4).trans (Nat.le_add_right _ _))

theorem compile_limits (all : ∀ i, i ∈ ks) :
    Limits (book xs ks w t) (compile xs ks w t) (capacity (Fintype.card K) (Fintype.card V))
      (6*t.nodes) := by
  let k := Fintype.card K
  let z := scale k (Fintype.card V)
  let p := 2^(k*k)
  let m := z*z*(p*p)
  have four : 4 ≤ z := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have pos : 1 ≤ z := (show 1 ≤ 4 by decide).trans four
  have panelPos : 1 ≤ p := Nat.pow_pos (by decide : 0 < 2)
  have sq : z ≤ z*z := Nat.le_mul_of_pos_right _ pos
  have big : z*z ≤ m := Nat.le_mul_of_pos_right _ (Nat.mul_pos panelPos panelPos)
  have large := sq.trans big
  have one := pos.trans large
  have rows (u : Term V K) : (book xs ks w u).layout.length ≤ m :=
    (row_bound xs w u all).trans large
  induction t with
  | empty i =>
    have small : Fintype.card Unit ≤ m := by simpa using one
    exact (literal_limits (n := 0) one small (fun _ : Unit => [])
      (fun _ => some (start V K)) (fun _ => rfl)).weaken (show 1 ≤ 6 by decide)
  | leaf v i =>
    have small : Fintype.card (Bool × Bool) ≤ m := by
      rw [Fintype.card_prod,Fintype.card_bool]
      exact four.trans large
    exact (literal_limits (n := 2) one small Counter.leafBits (flags xs v i)
      (fun _ => rfl)).weaken (show 1 ≤ 6 by decide)
  | paint i j t ih =>
    have h := ih.transfer one (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t))
      (rows t) (rows (.paint i j t))
    exact h.weaken (by rw [Term.nodes]; omega)
  | link i j t ih =>
    have h := ih.transfer one (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t))
      (rows t) (rows (.link i j t))
    exact h.weaken (by rw [Term.nodes]; omega)
  | fork l r il ir =>
    have pc : Fintype.card (Panel K) = p := by
      simp only [Panel,Fintype.card_fun,Fintype.card_bool,← pow_mul,p,k]
    have panelRows : (Sparse.panel ks).layout.length ≤ p := by
      rw [Ledger.layout_length]
      exact Sparse.panel_bound ks []
    have ppBound : p*p ≤ m := Nat.le_mul_of_pos_left _ (pos.trans sq)
    have cellsOk : Limits (Sparse.panel ks) (matrix ks) m 1 :=
      literal_limits (n := ks.length * ks.length) one
        (pc.le.trans ((Nat.le_mul_of_pos_right _ panelPos).trans ppBound))
        (cells ks) id (fun _ => by simp [cells,List.length_product])
    have lr := pair_rows _ _ (row_bound xs w l all) (row_bound xs w r all)
    have pp := pair_rows _ _ panelRows panelRows
    have children := il.cross ir one (lr.trans big)
    have panels := cellsOk.cross cellsOk one (pp.trans ppBound)
    have pairs := pair_rows _ _ lr pp
    have h := (children.cross panels one pairs).transfer one
      (merge xs w l r (table xs (clip w) (.fork l r))) pairs (rows (.fork l r))
    exact h.weaken (by rw [Term.nodes]; omega)

theorem directory_size (all : ∀ i, i ∈ ks) (target : ℕ) {l : ℕ}
    (len : (compile xs ks w t 0 []).1.length ≤ l) :
    csize (directory target (book xs ks w t) (compile xs ks w t 0 []).2) ≤
      listBudget (scale (Fintype.card K) (Fintype.card V)) (l+7) := by
  let b := compile xs ks w t 0 []
  have cells := ((compile_works xs ks w t).run [] 0 [] (CountProgram.Builder.Keeps.refl [])).2
  apply listBudget_bound
  · rw [directory,List.length_map]
    exact row_bound xs w t all
  · intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have name : (b.2 u).1 ≤ (strip [] b.1).length+1 := (cells u hu).1.1
    rw [strip,List.length_map] at name
    have short : b.1.length ≤ l := len
    have bit := csize_bool_le (finalBit target u)
    change (b.2 u).1+1 + (csize (finalBit target u) + 1 + 1) + 1 ≤ _
    omega

theorem packet_size (all : ∀ i, i ∈ ks) :
    csize (prepare xs ks w t) ≤ budget (Fintype.card K) (Fintype.card V) t.nodes ks.length := by
  let d := t.nodes * (2*ks.length*ks.length+2)
  let l := instructions (Fintype.card K) (Fintype.card V) t.nodes
  let b := compile xs ks w t 0 []
  have width : (book xs ks w t).width ≤ d := by rw [width_eq]; exact questions_length ks t
  have growth := compile_limits xs w t all 0 [] d
    (by rw [Nat.zero_add]; exact width)
    (by simp [CountProgram.Guarded.Narrow]) (by simp [CountProgram.Builder.Bounded,strip])
  have len : b.1.length ≤ l := by
    have le := growth.len
    rw [List.length_nil,Nat.zero_add] at le
    exact le
  have size : (strip [] b.1).length ≤ l := by rw [strip,List.length_map]; exact len
  have prog := program_size growth.masks growth.lines size
  have root := directory_size xs w t all (value xs (clip w) t) len
  simp only [prepare,budget,csize_prod,csize_nat]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ width)
    (Nat.add_le_add_right (Nat.add_le_add prog root) 1)) 1

end HasseJump.Clique.Verifier.Weighted.Ties
