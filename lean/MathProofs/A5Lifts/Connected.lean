import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathProofs.A5Lifts.Minimal

/-! # Certifying connected lifts by descent to vertex zero -/

namespace A5Lifts
open EGLinearC3

/-- A 16-bit field stores a 9-bit parent and a nonnegative height. -/
def parent (tree x : ℕ) := (tree >>> (16 * x)) % 512

def height (tree x : ℕ) := (tree >>> (16 * x + 9)) % 128

def spanning (B : BaseKind) (a : List ℕ) (tree : ℕ) : Bool :=
  every B.numVerts fun u => every 60 fun t =>
    let x := u * 64 + t
    let y := parent tree x
    (x == 0) || (edge B a y x && (height tree y < height tree x))

theorem spanning_sound {B : BaseKind} {a : List ℕ} {tree : ℕ}
    (h : spanning B a tree = true) : (lift B (labels B a)).Connected := by
  have h0 : Good B 0 := by cases B <;> unfold Good <;> decide
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨unpack B 0 h0, ?_⟩
  have go (d : ℕ) (x : ℕ) (hx : Good B x) (hd : height tree x = d) :
      (lift B (labels B a)).Reachable (unpack B 0 h0) (unpack B x hx) := by
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      have he := every_iff.mp (every_iff.mp h _ hx.1) _ hx.2
      have eq : x / 64 * 64 + x % 64 = x := by omega
      dsimp only at he
      rw [eq] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
      rcases he with rfl | ⟨hy, lt⟩
      · exact SimpleGraph.Reachable.refl _
      · have hv : Good B (parent tree x) := by
          simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at hy
          exact ⟨BaseKind.adjBool_lt_left hy.1.1.1, hy.1.1.2⟩
        exact (ih _ (lt_of_lt_of_eq lt hd) _ hv rfl).trans
          (edge_sound (c := labels B a) (fun _ _ => rfl) hv hx hy).reachable
  rintro ⟨v,g⟩
  obtain ⟨i, hi, rfl⟩ := elem_surjective g
  have hv := v.isLt
  have hx : Good B (v.val * 64 + i) := by unfold Good; omega
  have e : unpack B (v.val * 64 + i) hx = (v, elem i) := by
    apply Prod.ext
    · exact Fin.ext (show (v.val * 64 + i) / 64 = v.val by omega)
    · exact congrArg elem (show (v.val * 64 + i) % 64 = i by omega)
  rw [← e]
  exact go _ _ hx rfl

end A5Lifts
