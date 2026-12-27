import MathProofs.HasseJump.ThinLayout
import MathProofs.HasseJump.LinearTape
import MathProofs.HasseJump.SlotColours
import MathProofs.HasseJump.Hardness

/-! # A single coded query for either interpretation of the links -/

namespace HasseJump.Thin
open HasseTreedepth Param Clique Clique.Slots.Syntax

/-- Only the height-two order, palette size and named instructions have
a machine representation. The linear term witnesses the input promise. -/
abbrev Query (directed : Bool) :=
  {z : ShortOrder × ℕ × Tape //
    ∃ t : Term (Fin z.1.val.code.N) (Fin z.2.1), Linear t ∧ z.2.2 = named t ∧
      t.Presents directed (if directed then Covers z.1.val.code.rel
        else HasseAdj z.1.val.code.rel)}

instance {d : Bool} : Code (Query d) := Code.via Subtype.val Subtype.val_injective

namespace Grid

private theorem number_linear {V K J : Type} (f : K → J) {t : Term V K} (h : Linear t) :
    Linear (Compiler.number f t) := by
  induction h with
  | seed i => exact .seed _
  | add _ v i ih => exact ih.add v (f i)
  | rename _ i j ih => exact ih.rename (f i) (f j)
  | join _ i j ih => exact ih.join (f i) (f j)

variable (x : Grid)

def program := Sweep.tape x.build.target x.times x.colours

noncomputable def tree :=
  Sweep.emit (x.build.windows x.intervals) x.build.target.rel (List.finRange x.build.target.N)

theorem program_eq : x.program = named (Compiler.number (ink x.q) x.tree) := by
  rw [named,Compiler.encode_number]
  exact Sweep.tape_eq x.build.target (x.build.windows x.intervals)
    (Fin.val ∘ ink x.q) rfl x.times x.colours x.times_eq x.colours_eq

theorem tree_spec :
    Linear x.tree ∧ x.tree.nodes ≤ (x.build.target.N+1)^2 ∧
    x.tree.Presents true x.build.target.rel := by
  have meet := x.build.windows_support x.intervals x.supports
  obtain ⟨lin,len,d,_⟩ := Sweep.emit_spec _ x.build.target.rel meet
    x.build.target_order.irrefl (List.finRange _) (List.nodup_finRange _) (by simp)
  rw [List.length_finRange] at len
  exact ⟨lin,len,d⟩

theorem program_length : x.program.length ≤ (x.build.target.N+1)^2 := by
  rw [program_eq,named,Compiler.encode_number,encode_length]
  exact x.tree_spec.2.1

theorem program_presents :
    let t := Compiler.number (ink x.q) x.tree
    Linear t ∧ t.Presents true (Covers x.build.target.rel) ∧
      t.Presents false (HasseAdj x.build.target.rel) := by
  have h := Compiler.number_presents (ink_injective x.q) x.tree_spec.2.2
  have edge (i j) := (h.2.2 i j).trans (x.build.target_cover i j)
  exact ⟨number_linear _ x.tree_spec.1,⟨h.1,h.2.1,edge⟩,h.1,h.2.1,
    fun i j => (symmetric_read (Compiler.number (ink x.q) x.tree) i j).trans
      (or_congr (edge i j) (edge j i))⟩

def query (directed : Bool) : Query directed :=
  ⟨(x.build.reduce,8*x.q+7,x.program),by
    obtain ⟨lin,d,u⟩ := x.program_presents
    refine ⟨Compiler.number (ink x.q) x.tree,lin,x.program_eq,?_⟩
    cases directed
    · exact u
    · exact d⟩

end Grid
end HasseJump.Thin
