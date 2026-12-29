import MathProofs.HasseJump.ExpressionLocalAdaptive

/-! # The cost of listing the local supports

Concatenate the actual binary directories in request order. A skipped
request contributes the one subset of the empty set. When the original
order is empty there are no requests at all.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax
open Verifier.PacketDepth (list_depth machine)
open Parts (part Index ByPalette vertices_bound)
open Exterior (allSets)

variable (d : Bool)

def rows (q : Index) := allSets (request d (part q.1 q.2)).code.N

def directory (p : Poset) := ((List.range p.code.N).map fun i => rows d (p,i)).flatten

theorem directory_length (p : Poset) :
    (directory d p).length =
      ((List.range p.code.N).map fun i => 2^(request d (part p i)).code.N).sum := by
  simp only [directory,List.length_flatten,List.map_map,Function.comp_def,rows,Exterior.count]

theorem lower (p : Poset) : 2^residual d p ≤ (directory d p).length + 1 := by
  rw [directory_length]
  by_cases h : p.code.N = 0
  · rw [residual,h,List.range_zero,List.map_nil]
    exact le_rfl
  have ne : ((List.range p.code.N).map fun i => (request d (part p i)).code.N) ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    rw [List.length_map,List.length_range,List.length_nil] at e
    exact h e
  have m : residual d p ∈ (List.range p.code.N).map fun i => (request d (part p i)).code.N :=
    maxList_mem ne
  obtain ⟨i,hi,e⟩ := List.mem_map.mp m
  apply Nat.le_succ_of_le
  have hit : 2^residual d p ∈
      (List.range p.code.N).map (fun j => 2^(request d (part p j)).code.N) :=
    List.mem_map.mpr ⟨i,hi,congrArg (fun x : ℕ => (2 : ℕ)^x) e⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit

theorem rows_time (M : CostModel) : Within M (fee d) (rows d) := by
  have lim (q : Index) : csize q ≤ fee d q := Nat.le_add_right _ _
  have r := Within.of_pts (Parts.pts_part.comp (pts_request (M := M) d)) lim
  have cap : PolyIn (fun q : Index => 2^(request d (part q.1 q.2)).code.N) (fee d) := by
    refine PolyIn.self.mono fun q => ?_
    unfold fee cost
    omega
  exact r.comp (Exterior.sets_time M) (cap.add r.2)

theorem directory_time (M : CostModel) : Within M (budget d) (directory d) := by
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
    exact Nat.add_le_add (csize_env_le (q := (q,xs q)) hi) (cost_le d q (List.mem_range.mp hi))
  exact (prep.comp (Parts.map_time (rows_time d M)) bound).post PTS.flatten

def Writer (M : CostModel) (A : Poset → Prop) :=
  ∃ t, M.Runs (directory d) t ∧ ByPalette d A t

theorem of_power (M : CostModel) {A : Poset → Prop}
    (h : ByPalette d A (fun p => 2^residual d p)) : Writer d M A := by
  have tags : ByPalette d A (fun p => Exterior.volume (Profiles.width d p)) :=
    ⟨Exterior.volume,0,fun _ _ => by rw [pow_zero,mul_one]⟩
  obtain ⟨t,run,time⟩ := (directory_time d M).1
  exact ⟨t,run,((h.add tags).add (vertices_bound d A)).poly time⟩

theorem writer_iff (A : Poset → Prop) :
    Writer d treeModel A ↔ ByPalette d A (fun p => 2^residual d p) := by
  refine ⟨?_,of_power d treeModel⟩
  rintro ⟨t,run,time⟩
  obtain ⟨a,c,depth⟩ := machine run
  have affine : PolyIn (fun p => a + c * (t p+1)) t :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  have cap := ((vertices_bound d A).poly polyIn_csize_posets).add (time.poly affine)
  apply cap.poly
  refine (PolyIn.self.add (PolyIn.const 1)).mono fun p => ?_
  have b := (list_depth (directory d p)).trans (depth p)
  rw [Nat.add_assoc] at b
  exact (lower d p).trans (Nat.add_le_add_right b _)

end HasseJump.Clique.Search.LocalSupports
