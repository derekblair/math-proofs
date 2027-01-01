import MathProofs.HasseJump.ExpressionExteriorSpan

/-! # A two-colour matching with long edges in the input numbering

On 2m names pair i with m+i. A union of single edges uses two
colours. In the given order every interval containing the two ends
of any edge has at least m+1 vertices.
-/

namespace HasseJump.Clique.Search.Exterior.Matching
open HasseTreedepth Param Term Finset
open Profiles (width target)

def diagram (m : ℕ) : Poset where
  code := ⟨m+m,fun x y => decide (x.val < m ∧ x.val + m = y.val)⟩
  isPoset := by
    change IsStrictOrder (Fin (m+m))
      (fun x y => decide (x.val < m ∧ x.val+m = y.val) = true)
    simp only [decide_eq_true_eq]
    refine { irrefl := ?_, trans := ?_ }
    · intro x; omega
    · intro x y z; omega

variable {m : ℕ}

theorem arcs (x y : Fin (m+m)) :
    Covers (diagram m).code.rel x y ↔ x.val < m ∧ x.val + m = y.val := by
  have rel (u v : Fin (m+m)) : (diagram m).code.rel u v ↔ u.val < m ∧ u.val+m = v.val :=
    by change decide (u.val < m ∧ u.val+m = v.val) = true ↔ _; rw [decide_eq_true_eq]
  refine ⟨fun h => (rel x y).mp h.1,fun h => ⟨(rel x y).mpr h,?_⟩⟩
  intro z a b
  have left := (rel x z).mp a
  have right := (rel z y).mp b
  omega

theorem neighbours (d : Bool) (x y : Fin (m+m)) :
    target d (diagram m) x y ∨ target d (diagram m) y x ↔
      x.val+m = y.val ∨ y.val+m = x.val := by
  cases d <;> simp only [target,Bool.cond_false,Bool.cond_true,und,arcs] <;> omega

theorem reduced (d : Bool) (m : ℕ) : Reduced (target d (diagram m)) := by
  intro x y eq
  let z : Fin (m+m) := ⟨if x.val < m then x.val+m else x.val-m,by
    have bound : x.val < m+m := x.isLt
    split <;> omega⟩
  have a : x.val+m = z.val ∨ z.val+m = x.val := by
    dsimp only [z]
    split <;> omega
  have b := (neighbours d y z).mp
    ((or_congr (eq z).1 (eq z).2).mp ((neighbours d x z).mpr a))
  have lx : x.val < m+m := x.isLt
  have ly : y.val < m+m := y.isLt
  apply Fin.ext
  omega

theorem contact (d : Bool) (pos : 0 < m) : Contact (target d (diagram m)) univ := by
  let x : Fin (m+m) := ⟨0,by omega⟩
  let y : Fin (m+m) := ⟨m,by omega⟩
  rcases (neighbours d x y).mpr (.inl (Nat.zero_add m)) with e | e
  · exact ⟨x,mem_univ _,y,mem_univ _,e⟩
  · exact ⟨y,mem_univ _,x,mem_univ _,e⟩

theorem interval_lower {d : Bool} {k : ℕ} (pos : 0 < m)
    (h : AdmitsOn d (diagram m) (natural (diagram m)) k) : m+1 ≤ k := by
  obtain ⟨x,y,e,a,b⟩ := short_edge (reduced d m) (contact d pos) h
  have := (neighbours d x y).mp (.inl e)
  omega

end HasseJump.Clique.Search.Exterior.Matching
