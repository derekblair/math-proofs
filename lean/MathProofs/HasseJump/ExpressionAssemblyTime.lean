import MathProofs.HasseJump.ExpressionAssemblyCost

/-! # Total cost from the order alone

Neither the palette nor the number of profiles is supplied. Take the
maximum of the actual local products, which may be smaller than the
product of the two maxima.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)

def work (d : Bool) (p : Poset) := capacity (quotient p).code.N (width d p)

def peak (d : Bool) (p : Poset) :=
  maxList (2 :: (List.range p.code.N).map fun i => work d (part p i))

def budget (d : Bool) (p : Poset) := peak d p + p.code.N

theorem work_le (d : Bool) (p : Poset) {i : ℕ} (hi : i < p.code.N) :
    work d (part p i) ≤ peak d p :=
  le_maxList_of_mem (List.mem_cons_of_mem 2 (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem peak_le (d : Bool) (p : Poset) {b : ℕ} (base : 2 ≤ b)
    (le : ∀ i < p.code.N, work d (part p i) ≤ b) : peak d p ≤ b := by
  apply maxList_le
  intro j hj
  rcases List.mem_cons.mp hj with rfl | m
  · exact base
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact le i (List.mem_range.mp hi)

theorem palette_mem (d : Bool) (p : Poset) :
    width d p = 1 ∨ ∃ i < p.code.N, width d (part p i) = width d p := by
  have hit : colours (scripts d p) ∈ 1 :: (scripts d p).map Prod.fst :=
    maxList_mem (by simp)
  rw [palette_eq,scripts,List.map_map] at hit
  rcases List.mem_cons.mp hit with eq | m
  · exact .inl eq
  obtain ⟨i,hi,e⟩ := List.mem_map.mp m
  exact .inr ⟨i,List.mem_range.mp hi,(script_width d p i).symm.trans e⟩

theorem power_le (d : Bool) (p : Poset) :
    2^(width d p * width d p) ≤ peak d p := by
  rcases palette_mem d p with e | ⟨i,hi,e⟩
  · rw [e]
    exact le_maxList_of_mem List.mem_cons_self
  · rw [← e]
    exact (Nat.le_mul_of_pos_left _ (show 0 <
      (width d (part p i) + 1)^(quotient (part p i)).code.N from
        Nat.pow_pos (Nat.succ_pos _))).trans (work_le d p hi)

theorem input_time (M : CostModel) (d : Bool) :
    Within M (budget d) (fun p => p) := by
  have n : PolyIn (fun p : Poset => p.code.N) (budget d) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have size := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  obtain ⟨u,h,t⟩ := (PTS.ident (M := M) (α := Poset)).1
  exact ⟨⟨u,h,PolyIn.comp (f := id) t size⟩,size⟩

theorem calls_time {M : CostModel} {d : Bool} {B : Type} [Code B]
    {f : Index → B} (h : Within M (localCost d) f) :
    Within M (budget d) (fun p => (List.range p.code.N).map fun i => f (p,i)) := by
  let xs := fun p : Poset => List.range p.code.N
  have start := input_time M d
  have prep : Within M (budget d) (fun p => (p,xs p)) :=
    start.pair (start.post (PTS.range' (pts_posetCode.comp pts_N)))
  have bound : PolyIn (fun p => largestCall (localCost d) (p,xs p)) (budget d) := by
    refine (prep.2.add (prep.2.add PolyIn.self)).mono fun p => ?_
    apply Nat.add_le_add_left
    apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact Nat.add_le_add (csize_env_le (q := (p,xs p)) hi)
      (Nat.add_le_add (work_le d p (List.mem_range.mp hi)) (size_le p i))
  exact prep.comp (map_time h) bound

theorem scripts_time (M : CostModel) (d : Bool) : Within M (budget d) (scripts d) :=
  calls_time (script_time M d)

theorem assemble_time (M : CostModel) (d : Bool) : Within M (budget d) (assemble d) := by
  have ss := scripts_time M d
  have size := (input_time M d).post (pts_posetCode.comp pts_N)
  exact (ss.post pts_colours).pair (size.pair (ss.post pts_body))

end HasseJump.Clique.Search.Parts
