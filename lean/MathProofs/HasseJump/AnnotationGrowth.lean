import MathProofs.HasseJump.AnnotationCompose
import MathProofs.HasseJump.CountTemplateSize

/-! # Size accounting for the three ledger operations

An operation emits at most m pairs of cells. The same m bounds the
number of products in any one sum. The mask length is charged separately.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded
open HasseTreedepth Param
open Binary (Word)

structure Growth (d m n : ℕ) (p q : Program) : Prop where
  masks : Narrow d q
  lines : Bounded (strip [] q) m
  len : q.length ≤ p.length + 2*m*n

variable {d m n k : ℕ} {p q r : Program}

theorem Growth.append (h : Growth d m n p q) (u : Growth d m k q r) :
    Growth d m (n+k) p r := by
  refine ⟨u.masks,u.lines,u.len.trans ?_⟩
  rw [Nat.mul_add,← Nat.add_assoc]
  exact Nat.add_le_add_right h.len _

variable {A : Type} [DecidableEq A]

def Limits (a : Ledger A) (s : Writer A) (m n : ℕ) : Prop :=
  ∀ o p d, o + a.width ≤ d → Narrow d p → Bounded (strip [] p) m →
    Growth d m n p (s o p).1

omit [DecidableEq A] in
theorem Limits.weaken {a : Ledger A} {s : Writer A} (h : Limits a s m n) (le : n ≤ k) :
    Limits a s m k := by
  intro o p d off masks lines
  have x := h o p d off masks lines
  exact ⟨x.masks,x.lines,x.len.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)⟩

theorem emit_growth (pos : 1 ≤ m) (masks : Narrow d p) (lines : Bounded (strip [] p) m)
    (xs : List A) (f : A → RowLine) (rows : xs.length ≤ m)
    (short : ∀ u, Short d (f u)) (size : ∀ u, (f u).length ≤ m) :
    Growth d m 1 p (emit p f xs).1 := by
  let g := fun u => resolve [] (f u)
  have eq : strip [] (emit p f xs).1 = (batch (strip [] p) g xs).1 :=
    congrArg Prod.fst (read_emit [] p f g xs (fun _ => rfl))
  refine ⟨narrow_emit masks short,?_,?_⟩
  · rw [eq]
    apply lines.batch_rows pos
    intro u
    rw [show g u = (f u).map Prod.snd from resolve_nil _,List.length_map]
    exact size u
  · have len := congrArg List.length eq
    rw [batch_length] at len
    simp only [strip,List.length_map] at len
    rw [len,Nat.mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 rows) _

omit [DecidableEq A] in
theorem singles (xs : List A) {B : Type} (f : A → List B) (le : ∀ u, (f u).length ≤ 1) :
    (xs.flatMap f).length ≤ xs.length := by
  rw [List.length_flatMap]
  exact (sum_map_le_of_mem (l := xs) (v := fun u => (f u).length) (B := 1)
    (fun u _ => le u)).trans_eq (Nat.mul_one _)

theorem literal_limits {I : Type} [Fintype I] (pos : 1 ≤ m) (small : Fintype.card I ≤ m)
    (bits : I → Word) (val : I → A) (len : ∀ i, (bits i).length = n) :
    Limits (Ledger.literal n bits val) (literal n bits val) m 1 := by
  intro o p d off masks lines
  change o+n ≤ d at off
  refine emit_growth pos masks lines (Ledger.literal n bits val).layout
    (choices o bits val) ?_ ?_ ?_
  · rw [Ledger.layout_length]
    exact (Ledger.card_literal _ _ _ _).trans small
  · intro u e he
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp he
    have bound : (guardBits o (bits i)).length ≤ d := by rw [guard_length,len]; exact off
    exact short_mark bound (wire 1 (decide (val i = u))) e mem
  · intro u
    unfold choices
    refine le_trans (singles _ _ ?_) ?_
    · intro i
      rw [mark,List.length_map,wire]
      cases decide (val i = u) <;> decide
    · rw [Finset.length_toList,Finset.card_univ]
      exact small

end HasseJump.Clique.Verifier.Sparse.Circuit
