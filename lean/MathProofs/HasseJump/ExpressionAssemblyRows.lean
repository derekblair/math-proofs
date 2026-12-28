import MathProofs.HasseJump.ExpressionAssemblyTime

/-! # Writing the numerical keys of all successful local searches

The output is an explicit concatenation, with one row per partial
colouring and future matrix in each final local palette. The width and
the quotient size for each component are computed from the order.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)

def dimensions (d : Bool) (q : Index) :=
  ((quotient (part q.1 q.2)).code.N,(script d q.1 q.2).1)

def panel (d : Bool) (q : Index) :=
  let a := dimensions d q
  Coded.rows a.1 a.2

def directory (d : Bool) (p : Poset) :=
  ((List.range p.code.N).map fun i => panel d (p,i)).flatten

theorem rows_length (n k : ℕ) : (Coded.rows n k).length = capacity n k := by
  have eq := congrArg List.length (Coded.rows_eq n k)
  rwa [List.length_map,keys_length,List.length_finRange,List.length_finRange] at eq

theorem panel_length (d : Bool) (p : Poset) (i : ℕ) :
    (panel d (p,i)).length = work d (part p i) := by
  simp only [panel,dimensions,rows_length,script_width,work]

theorem directory_length (d : Bool) (p : Poset) :
    (directory d p).length = ((List.range p.code.N).map fun i => work d (part p i)).sum := by
  simp only [directory,List.length_flatten,List.map_map,Function.comp_def,panel_length]

theorem work_le_length (d : Bool) (p : Poset) {i : ℕ} (hi : i < p.code.N) :
    work d (part p i) ≤ (directory d p).length := by
  rw [directory_length]
  have m : work d (part p i) ∈ (List.range p.code.N).map (fun j => work d (part p j)) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ m

theorem dimensions_time (M : CostModel) (d : Bool) :
    Within M (localCost d) (dimensions d) := by
  have lim (q : Index) : csize q ≤ localCost d q := Nat.le_add_right _ _
  have r := ((pts_part (M := M)).comp Profiles.pts_quotient).comp (pts_posetCode.comp pts_N)
  exact (Within.of_pts r lim).pair ((script_time M d).post PTS.fst)

theorem rows_time (M : CostModel) :
    Within M (fun a : ℕ × ℕ => capacity a.1 a.2 + csize a)
      (fun a => Coded.rows a.1 a.2) := by
  refine Coded.unpad (N := Prod.fst) (K := Prod.snd) PTS.fst PTS.snd ?_
  have v : PTS M fun q : Coded.Pad (@Prod.fst ℕ ℕ) Prod.snd => q.val :=
    PTS.ident.recode fun _ => rfl
  exact Coded.pts_rows v.fst'.fst' v.fst'.snd'
    (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _))

theorem panel_time (M : CostModel) (d : Bool) : Within M (localCost d) (panel d) := by
  have size := dimensions_time M d
  have cap : PolyIn (fun q => capacity (dimensions d q).1 (dimensions d q).2) (localCost d) := by
    apply PolyIn.self.mono
    intro q
    simp only [dimensions,script_width]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  exact size.comp (rows_time M) (cap.add size.2)

theorem directory_time (M : CostModel) (d : Bool) : Within M (budget d) (directory d) :=
  (calls_time (panel_time M d)).post PTS.flatten

end HasseJump.Clique.Search.Parts
