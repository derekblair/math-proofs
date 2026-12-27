import MathProofs.HasseJump.ThinProfileCost
import MathProofs.HasseJump.ThinSATCost
import MathProofs.HasseJump.SlotSyntaxBounds
import MathProofs.HasseJump.ThinMachine

/-! # Charging all nonadaptive calls, including generation of the range -/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param Clique.Slots.Syntax Palette

def budget (x : Formula) := calls x.1 + csize x

def volume (x : Formula) := width x.1 + (width x.1 + (matrix x).length)

theorem batch_length (x : Formula) : (batch x).length = calls x.1 := by
  rw [batch,List.length_map,List.length_range]

theorem dimensions (x : Formula) {y : Grid} (hy : y ∈ batch x) :
    y.q = width x.1 ∧ y.size = volume x := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨rfl,rfl⟩

theorem volume_size : PolyIn volume csize := by
  have n : PTS treeModel fun x : Formula => x.1 := PTS.fst
  have w : PolyIn (fun x : Formula => width x.1) csize :=
    (n.comp pts_width).2.mono fun x => Nat.le_succ _
  exact w.add (w.add matrix_size)

variable {M : CostModel}

theorem calls_time : Within M budget (fun x : Formula => calls x.1) := by
  have n : PTS M fun x : Formula => x.1 := PTS.fst
  have args := ((n.comp pts_width).add (PTS.const 1)).pair (n.comp pts_letters)
  have initial := Within.of_pts (s := budget) args (fun _ => Nat.le_add_left _ _)
  obtain ⟨u,make,cu⟩ := initial.1
  obtain ⟨t,g,poly,run,ct⟩ := runs_powF (M := M)
  let data := fun x : Formula => (width x.1 + 1,letters x.1)
  have count : PolyIn (fun x : Formula => calls x.1) budget :=
    PolyIn.self.mono fun x => Nat.le_add_right _ _
  have size : PolyIn (fun x : Formula => calls x.1 + (width x.1 + 1) + letters x.1) budget := by
    refine (count.add initial.2).mono fun x => ?_
    simp only [csize_prod,csize_nat]
    omega
  have time : PolyIn (fun x => t (data x)) budget := by
    have p : PolyIn (fun x => t (data x)) (fun x =>
        calls x.1 + (width x.1 + 1) + letters x.1) :=
      PolyIn.of_poly poly (fun x => ct (data x))
    exact PolyIn.comp (f := id) p size
  exact ⟨⟨_,M.of_eq (M.comp make run) (fun x =>
    (powF_eq (width x.1+1) (letters x.1)).symm),cu.add time⟩,
    count.add (PolyIn.const 1)⟩

theorem batch_time : Within M budget batch := by
  have emit : PTS M fun u : Formula × ℕ =>
      (List.range u.2).map (job (width u.1.1) (letters u.1.1) (matrix u.1)) := by
    refine PTS.map₂ (F := fun (u : Formula × ℕ) =>
      job (width u.1.1) (letters u.1.1) (matrix u.1)) (PTS.range' PTS.snd) ?_
    have x : PTS M fun p : (Formula × ℕ) × ℕ => p.1.1 := PTS.fst.fst'
    exact pts_job (x.fst'.comp pts_width) (x.fst'.comp pts_letters) (x.comp pts_matrix) PTS.snd
  have keep : Within M budget (fun x : Formula => x) :=
    Within.of_pts PTS.ident fun _ => Nat.le_add_left _ _
  exact (keep.pair calls_time).post emit

end HasseJump.Thin.SAT
