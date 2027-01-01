import MathProofs.HasseJump.ExpressionAssemblyRows
import MathProofs.HasseJump.ExpressionNeighborhoods

/-! # Local diversity and the exact power condition on families

The palette in the exponent of each colouring count is the palette of
that component. The parameter in the time bound is the global palette.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient diversity)

def localDiversity (p : Poset) :=
  maxList ((List.range p.code.N).map fun i => diversity (part p i))

def byLocalDiversity : Parameterized where
  I := Poset
  size := fun p => p.code.N
  param := localDiversity

theorem peak_diversity (d : Bool) (p : Poset) :
    peak d p ≤ capacity (localDiversity p * 2) (localDiversity p * 2 + 1) := by
  have base : 2 ≤ capacity 0 1 := by decide
  refine peak_le d p ?_ (fun i hi => ?_)
  · have h : 1 ≤ localDiversity p * 2 + 1 := Nat.succ_pos _
    refine (base.trans (Coded.capacity_mono h)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.zero_le _))
  · have le : diversity (part p i) ≤ localDiversity p :=
      le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    have r := (Profiles.classes_le (part p i)).trans (Nat.mul_le_mul_right 2 le)
    have k := (Profiles.width_le d (part p i)).trans (Nat.succ_le_succ r)
    refine (Coded.capacity_mono k).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) r)

variable {M : CostModel} {B : Type} [Code B] {d : Bool} {f : Poset → B}

theorem by_neighborhoods (h : Within M (budget d) f) :
    ∃ t, M.Runs f t ∧ FPTBound byLocalDiversity (fun p => t p + csize (f p)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := h
  obtain ⟨C,e,le⟩ := a.add b
  let A := fun r => capacity (r*2) (r*2+1)
  refine ⟨t,run,fun r => C * (A r + 1)^e,e,?_⟩
  change ∀ p : Poset, t p + csize (f p) ≤ C * (A (localDiversity p)+1)^e * (p.code.N+1)^e
  intro p
  have cap : peak d p ≤ A (localDiversity p) := peak_diversity d p
  have big : budget d p + 1 ≤ (A (localDiversity p)+1) * (p.code.N+1) := by
    rw [budget,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.mul_assoc,← mul_pow]
  exact (le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _))

theorem assemble_fpt (M : CostModel) (d : Bool) :
    ∃ t, M.Runs (assemble d) t ∧
      FPTBound byLocalDiversity (fun p => t p + csize (assemble d p)) :=
  by_neighborhoods (assemble_time M d)

def demand (d : Bool) (p : Poset) :=
  maxList ((List.range p.code.N).map fun i =>
    (width d (part p i)+1)^(quotient (part p i)).code.N)

theorem peak_bound (d : Bool) (p : Poset) :
    peak d p ≤ 2 + demand d p * 2^(width d p * width d p) := by
  refine peak_le d p (Nat.le_add_right _ _) fun i hi => ?_
  have col : (width d (part p i)+1)^(quotient (part p i)).code.N ≤ demand d p :=
    le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have le := width_part p i d
  exact (Nat.mul_le_mul col (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul le le))).trans (Nat.le_add_left _ _)

def ByPalette (d : Bool) (A : Poset → Prop) (t : Poset → ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (e : ℕ), ∀ p, A p → t p ≤ g (width d p) * (p.code.N + 1)^e

variable {A : Poset → Prop} {t u : Poset → ℕ}

theorem ByPalette.add (h : ByPalette d A t) (l : ByPalette d A u) :
    ByPalette d A fun p => t p + u p := by
  obtain ⟨a,i,left⟩ := h
  obtain ⟨b,j,right⟩ := l
  refine ⟨fun k => a k + b k,i+j,fun p hp => ?_⟩
  rw [add_mul]
  have pos := Nat.succ_pos p.code.N
  exact Nat.add_le_add
    ((left p hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right i j))))
    ((right p hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left j i))))

theorem ByPalette.poly (h : ByPalette d A t) (cost : PolyIn u t) : ByPalette d A u := by
  obtain ⟨g,i,bound⟩ := h
  obtain ⟨c,e,time⟩ := cost
  exact ⟨fun w => Param.sup (fun _ => c) 0 * (g w+1)^e,i*e,fun p hp =>
    (time p).trans (query_bound (fun _ => c) e (le_refl 0) (bound p hp))⟩

theorem vertices_bound (d : Bool) (A : Poset → Prop) : ByPalette d A (fun p => p.code.N) :=
  ⟨fun _ => 1,1,fun _ _ => by simp⟩

theorem budget_bound (h : ByPalette d A (demand d)) : ByPalette d A (budget d) := by
  have mult : ByPalette d A (fun p => demand d p * 2^(width d p * width d p)) := by
    obtain ⟨g,e,le⟩ := h
    refine ⟨fun k => g k * 2^(k*k),e,fun p hp => ?_⟩
    rw [Nat.mul_right_comm (g (width d p))]
    exact Nat.mul_le_mul_right _ (le p hp)
  have top : ByPalette d A (peak d) := mult.poly
    (((PolyIn.const 2).add PolyIn.self).mono fun p => peak_bound d p)
  exact top.add (vertices_bound d A)

theorem run_of_demand (h : ByPalette d A (demand d)) (cost : Within M (budget d) f) :
    ∃ t, M.Runs f t ∧ ByPalette d A (fun p => t p + csize (f p)) := by
  obtain ⟨⟨t,run,x⟩,y⟩ := cost
  exact ⟨t,run,(budget_bound h).poly (x.add y)⟩

end HasseJump.Clique.Search.Parts
