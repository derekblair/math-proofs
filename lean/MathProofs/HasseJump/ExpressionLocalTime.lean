import MathProofs.HasseJump.ExpressionLocalAssembly

/-! # Separating the palette factor from the largest residual order

Use two to the number of remaining profiles, with a separate cost for
the palette. No power with the palette as base and the component size
as exponent is needed.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax
open Profiles (width)
open Parts (part Index ByPalette vertices_bound)

variable (d : Bool) (p : Poset)

def residual := maxList ((List.range p.code.N).map fun i => (request d (part p i)).code.N)

def budget := 2^residual d p + Exterior.volume (width d p) + p.code.N

theorem residual_le : residual d p ≤ Saturated.Local.residual d p := by
  apply maxList_le
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact (request_size d _).trans (le_maxList_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem pts_residual {M : CostModel} : PTS M (residual d) := by
  have r : PTS M fun q : Index => (request d (part q.1 q.2)).code.N :=
    (Parts.pts_part.comp (pts_request d)).comp (pts_posetCode.comp pts_N)
  exact pts_maxList (PTS.map₂ (F := fun q i => (request d (part q i)).code.N)
    (PTS.range' (pts_posetCode.comp pts_N)) r)

def fee (q : Index) := csize q + cost d (part q.1 q.2)

theorem cost_le {i : ℕ} (hi : i < p.code.N) : cost d (part p i) ≤ budget d p := by
  have le : (request d (part p i)).code.N ≤ residual d p :=
    le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    (Exterior.volume_mono (Parts.width_part p i d))) (Parts.size_le p i)

theorem time (M : CostModel) : Within M (budget d) (assemble d) := by
  have lim (q : Index) : csize q ≤ fee d q := Nat.le_add_right _ _
  have one : Within M (fee d) (fun q : Index => script d q.1 q.2) := by
    have item := Within.of_pts (Parts.pts_part (M := M)) lim
    have call := item.comp (solve_time d M) (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
    exact ((Within.of_pts Frontier.Exact.Blocks.pts_members lim).pair call).post Parts.pts_restore
  let xs := fun q : Poset => List.range q.code.N
  have start : Within M (budget d) (fun q => q) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have n := start.post (pts_posetCode.comp pts_N)
  have prep : Within M (budget d) (fun q => (q,xs q)) := start.pair (n.post (PTS.range' PTS.ident))
  have bound : PolyIn (fun q => Parts.largestCall (fee d) (q,xs q)) (budget d) := by
    refine (prep.2.add (prep.2.add PolyIn.self)).mono fun q => ?_
    apply Nat.add_le_add_left
    apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact Nat.add_le_add (csize_env_le (q := (q,xs q)) hi) (cost_le d q (List.mem_range.mp hi))
  have ss : Within M (budget d) (scripts d) := prep.comp (Parts.map_time one) bound
  exact (ss.post Parts.pts_colours).pair (n.pair (ss.post Parts.pts_body))

theorem by_palette (M : CostModel) {A : Poset → Prop}
    (h : ByPalette d A (fun q => 2^residual d q)) :
    Exterior.Fast M d A (assemble d) := by
  have tags : ByPalette d A (fun q => Exterior.volume (width d q)) :=
    ⟨Exterior.volume,0,fun _ _ => by rw [pow_zero,mul_one]⟩
  obtain ⟨⟨t,run,a⟩,b⟩ := time d M
  exact ⟨t,run,((h.add tags).add (vertices_bound d A)).poly (a.add b)⟩

end HasseJump.Clique.Search.LocalSupports
