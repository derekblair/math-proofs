import MathProofs.HasseJump.ThinDirected

/-! # Lower bounds with only the named directed tape and its dimensions -/

namespace HasseJump.Thin.Directed
open HasseTreedepth Param SixCycle

def columns (x : Directed) := x.data.1

def volume (x : Directed) := x.data.2.1 + x.data.2.2.length

noncomputable def jumps (x : Directed) := Thin.value x.problem

def Optimal (solve : Directed → List ℕ) :=
  Thin.Optimal (fun y => solve ⟨y⟩)

theorem volume_le (x : Directed) : volume x ≤ csize x := by
  change x.data.2.1 + x.data.2.2.length ≤ csize (x.data.1,x.data.2.1,x.data.2.2)
  rw [csize_prod,csize_prod,csize_nat,csize_nat,csize_list]
  omega

variable {M : CostModel} {measure : Directed → ℕ}

private theorem project {Y : Type} [Code Y] {solve : Directed → Y}
    (sz : ∀ x, measure x ≤ csize x) (fast : BinaryTime M solve measure columns) :
    BinaryTime M (fun y : Query true => solve ⟨y⟩) csize Thin.width := by
  apply (fast_iff_binary M _ _ _).mp
  obtain ⟨t,f,e,run,hf,bound⟩ := (fast_iff_binary M _ _ _).mpr fast
  obtain ⟨⟨a,forget,⟨C,b,cost⟩⟩,size⟩ := pts_mk (M := M)
  have len : PolyIn (fun y : Query true => measure ⟨y⟩ + 1) csize :=
    (size.mono fun y => sz ⟨y⟩).add (PolyIn.const 1)
  obtain ⟨B,r,limit⟩ := len
  refine ⟨_,_,b+r*e,M.comp forget run,hf.peak.peak.peak.affine C (B^e),fun y => ?_⟩
  have k : columns ⟨y⟩ ≤ 8 * Thin.width y + 7 := by
    change Thin.width y ≤ _
    omega
  exact (Nat.add_le_add (cost y) (bound ⟨y⟩)).trans (call_bound f k (limit y) C b e)

def Excluded (M : CostModel) (measure : Directed → ℕ) : Prop :=
  (¬ BinaryTime M jumps measure columns) ∧
    ∀ solve : Directed → List ℕ, Optimal solve → ¬ BinaryTime M solve measure columns

theorem lower_of_le (sourceBound : ¬ BinaryTime M Grid.answer Grid.size Grid.q)
    (sz : ∀ x, measure x ≤ csize x) : Excluded M measure := by
  have no := (Thin.binary_lower sourceBound true).2
  exact ⟨fun h => no.1 (project sz h),
    fun solve ok h => no.2 (fun y => solve ⟨y⟩) ok (project sz h)⟩

theorem binary_lower (sourceBound : ¬ BinaryTime M Grid.answer Grid.size Grid.q) :
    Excluded M volume ∧ Excluded M csize :=
  ⟨lower_of_le sourceBound volume_le,lower_of_le sourceBound (fun _ => le_rfl)⟩

end HasseJump.Thin.Directed
