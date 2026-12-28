import MathProofs.HasseJump.ExpressionAssembly
import MathProofs.HasseJump.BagBlocksCost
import MathProofs.HasseJump.ExpressionProfileCost

/-! # Charging the local suborders and restoring leaf indices

A map may have different size parameters on every call. For an upper
bound use the greatest charge on the actual list, with zero on an empty
list. The machine does not need to compute that maximum.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax Frontier.Exact.Blocks

variable {M : CostModel}

section
variable {A B C : Type} [Code A] [Code B] [Code C] {s : A × B → ℕ}

def largestCall (s : A × B → ℕ) (q : A × List B) :=
  csize q + maxList (q.2.map fun x => s (q.1,x))

private theorem sum_bound {v : A × B → ℕ} (h : PolyIn v s) :
    PolyIn (fun q : A × List B => (q.2.map fun x => v (q.1,x)).sum + q.2.length + 1)
      (largestCall s) := by
  obtain ⟨c,e,b⟩ := h
  have len : PolyIn (fun q : A × List B => q.2.length) (largestCall s) :=
    PolyIn.self.mono fun q => (length_le_csize_env q).trans (Nat.le_add_right _ _)
  have each : PolyIn (fun q => c * (largestCall s q + 1)^e) (largestCall s) :=
    ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun q => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro x hx
  have le : s (q.1,x) ≤ largestCall s q := by
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact le_maxList_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact (b _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))

theorem map_time {f : A × B → C} (h : Within M s f) :
    Within M (largestCall s) (fun q : A × List B => q.2.map fun x => f (q.1,x)) := by
  obtain ⟨⟨_,run,t⟩,size⟩ := h
  refine ⟨⟨_,M.map run,sum_bound t⟩,(sum_bound size).mono fun q => ?_⟩
  rw [csize_list,List.map_map,List.length_map]
  exact le_rfl

end

abbrev Index := Poset × ℕ

def cell (q : Index) (a b : ℕ) :=
  let xs := members q.1 q.2
  entry (rowsOf q.1.code.lt) (xs.getD a 0) (xs.getD b 0)

theorem cell_eq (q : Index) (a b : Fin (part q.1 q.2).code.N) :
    (part q.1 q.2).code.lt a b = cell q a.val b.val :=
  (getD_rowsOf q.1.code.lt (name q.1 q.2 a) (name q.1 q.2 b)).symm

theorem pts_part : PTS M fun q : Index => part q.1 q.2 := by
  have t : PTS M fun z : Index × ℕ × ℕ => cell z.1 z.2.1 z.2.2 :=
    pts_entry (pts_up (PTS.fst.comp (pts_posetCode.comp pts_rowsOf)))
      (PTS.getD' (pts_up pts_members) PTS.snd.fst' 0)
      (PTS.getD' (pts_up pts_members) PTS.snd.snd' 0)
  have rows : PTS M fun q : Index =>
      Param.matrixOf (List.range (members q.1 q.2).length) (cell q) :=
    PTS.matrixOf (rel := fun z : Index × ℕ × ℕ => cell z.1 z.2.1 z.2.2)
      (PTS.range' (PTS.length' pts_members)) t.1
  refine rows.recode fun q => ?_
  let p := part q.1 q.2
  change enc (p.code.N,rowsOf p.code.lt) = enc (Param.matrixOf (List.range p.code.N) (cell q))
  rw [rowsOf_eq_range _ (cell q) (cell_eq q),Param.matrixOf,List.length_range]

theorem pts_redirect : PTS M fun q : List ℕ × OpCode => redirect q.1 q.2 :=
  PTS.cond' (PTS.eq' PTS.snd.fst' (PTS.const 1))
    ((PTS.const 1).pair (PTS.snd.snd'.fst'.pair (PTS.getD' PTS.fst PTS.snd.snd'.snd' 0)))
    PTS.snd

theorem pts_restore : PTS M fun q : List ℕ × Source => restore q.1 q.2 :=
  PTS.snd.fst'.pair (PTS.map₂ (F := fun (q : List ℕ × Source) => redirect q.1)
    PTS.snd.snd'.snd' ((PTS.fst.fst'.pair PTS.snd).comp pts_redirect))

theorem pts_colours : PTS M colours :=
  pts_maxList (PTS.cons' (PTS.const 1) (PTS.map' PTS.fst))

theorem pts_body : PTS M body :=
  PTS.append' (PTS.append'
    (PTS.flatMap₂ (F := fun (_ : List Script) (s : Script) => s.2) PTS.ident PTS.snd.snd')
    (PTS.const [(0,0,0)])) (PTS.map' (PTS.const (2,0,0)))

def localCost (d : Bool) (q : Index) := csize q + Profiles.budget d (part q.1 q.2)

theorem script_time (M : CostModel) (d : Bool) :
    Within M (localCost d) (fun q : Index => script d q.1 q.2) := by
  have lim (q : Index) : csize q ≤ localCost d q := Nat.le_add_right _ _
  have input := Within.of_pts (pts_part (M := M)) lim
  have h := input.comp (Profiles.discover_time M d) (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  exact ((Within.of_pts pts_members lim).pair h).post pts_restore

end HasseJump.Clique.Search.Parts
