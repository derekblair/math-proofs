import MathProofs.HasseJump.ExpressionSaturateAssembly

/-! # Paying only for the remaining component quotients -/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param
open Parts (part Index ByPalette)
open Slots.Syntax (Within)

variable (d : Bool) (p : Poset)

def peak := maxList ((List.range p.code.N).map fun i => work d (part p i))
def budget := peak d p + p.code.N
def fee (q : Index) := csize q + cost d (part q.1 q.2)

theorem work_bound {i : ℕ} (hi : i < p.code.N) : work d (part p i) ≤ peak d p :=
  le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem peak_le : peak d p ≤ Parts.demand d p := by
  apply maxList_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (work_le d _).trans (le_maxList_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem piece_time (M : CostModel) :
    Within M (fee d) (fun q : Index => piece d q.1 q.2) := by
  have lim (q : Index) : csize q ≤ fee d q := Nat.le_add_right _ _
  have input := Within.of_pts (Parts.pts_part (M := M)) lim
  have h := input.comp (solve_time d M) (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  exact ((Within.of_pts Frontier.Exact.Blocks.pts_members lim).pair h).post Parts.pts_restore

theorem collect {M : CostModel} {B : Type} [Code B] {f : Index → B} (h : Within M (fee d) f) :
    Within M (budget d) (fun q => (List.range q.code.N).map fun i => f (q,i)) := by
  let xs := fun q : Poset => List.range q.code.N
  have start : Within M (budget d) (fun q => q) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have prep : Within M (budget d) (fun q => (q,xs q)) :=
    start.pair (start.post (PTS.range' (pts_posetCode.comp pts_N)))
  have bound : PolyIn (fun q => Parts.largestCall (fee d) (q,xs q)) (budget d) := by
    refine (prep.2.add (prep.2.add PolyIn.self)).mono fun q => ?_
    apply Nat.add_le_add_left
    apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact Nat.add_le_add (csize_env_le (q := (q,xs q)) hi)
      (Nat.add_le_add (work_bound d q (List.mem_range.mp hi)) (Parts.size_le q i))
  exact prep.comp (Parts.map_time h) bound

theorem time (M : CostModel) : Within M (budget d) (assemble d) := by
  have ss : Within M (budget d) (pieces d) := collect d (piece_time d M)
  have start : Within M (budget d) (fun q => q) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  exact (ss.post Parts.pts_colours).pair
    ((start.post (pts_posetCode.comp pts_N)).pair (ss.post Parts.pts_body))

theorem by_palette (M : CostModel) {A : Poset → Prop} (h : ByPalette d A (peak d)) :
    ∃ t, M.Runs (assemble d) t ∧ ByPalette d A (fun q => t q + csize (assemble d q)) := by
  obtain ⟨⟨t,run,x⟩,y⟩ := time d M
  exact ⟨t,run,(h.add (Parts.vertices_bound d A)).poly (x.add y)⟩

def residual := maxList ((List.range p.code.N).map fun i => (request d (part p i)).code.N)

theorem residual_bound : peak d p ≤ (residual d p+2)^(residual d p) := by
  apply maxList_le
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  let q := request d (part p i)
  have r : q.code.N ≤ residual d p := le_maxList_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have k := (Profiles.original_spec d q).1.trans (Nat.succ_le_succ r)
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ k) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) r)

def parameter : Parameterized where
  I := Poset
  size := fun q => q.code.N
  param := residual d

theorem fpt (M : CostModel) :
    ∃ t, M.Runs (assemble d) t ∧ FPTBound (parameter d)
      (fun q => t q + csize (assemble d q)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := time d M
  obtain ⟨C,e,le⟩ := a.add b
  let f := fun r : ℕ => (r+2)^r
  refine ⟨t,run,fun r => C * (f r + 1)^e,e,?_⟩
  change ∀ q : Poset, t q + csize (assemble d q) ≤ C * (f (residual d q)+1)^e * (q.code.N+1)^e
  intro q
  have small : peak d q ≤ f (residual d q) := residual_bound d q
  have big : budget d q + 1 ≤ (f (residual d q)+1) * (q.code.N+1) := by
    rw [budget,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.mul_assoc,← mul_pow]
  exact (le q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _))

end HasseJump.Clique.Search.Saturated.Local
