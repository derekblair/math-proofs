import MathProofs.HasseJump.ExpressionCoreAssembly

/-! # Parameter accounting for local computations with a promise

The solver may have no useful bound outside its family. Charge its
actual time and output on each part. Prefix sums majorize the factor
at each smaller palette without assuming that the factor is monotone.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax Frontier.Exact.Blocks
open Parts (Index ByPalette vertices_bound part)
open Profiles (width)
open Exterior (Fast fast_input Tapes)

variable {A B : Poset → Prop} {d : Bool} {M : CostModel} {w : Poset → Source}

theorem restrict_fast {Y : Type} [Code Y] {f : Poset → Y}
    (h : Fast M d B f) (sub : ∀ p, A p → B p) : Fast M d A f := by
  obtain ⟨t,run,g,e,b⟩ := h
  exact ⟨t,run,g,e,fun p hp => b p (sub p hp)⟩

/-- Every charged query is smaller in both parameters and satisfies the
promise, except possibly a fixed dummy on the discarded branch. -/
theorem call {Y : Type} [Code Y] {w : Poset → Y} {q : Poset → Poset} (gen : Fast M d A q) (solve : Fast M d B w)
    (ok : ∀ p, A p → q p = LocalSupports.empty ∨
      B (q p) ∧ width d (q p) ≤ width d p ∧ (q p).code.N ≤ p.code.N) :
    Fast M d A (fun p => w (q p)) := by
  obtain ⟨t,prep,fee⟩ := gen
  obtain ⟨u,run,g,e,b⟩ := solve
  have clock : ByPalette d A t := fee.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
  let z := LocalSupports.empty
  have cost : ByPalette d A (fun p => u (q p) + csize (w (q p))) := by
    refine ⟨fun k => u z + csize (w z) + Param.sup g k,e,fun p hp => ?_⟩
    rcases ok p hp with eq | ⟨mem,le,sz⟩
    · dsimp only
      rw [eq]
      exact (Nat.le_add_right _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    exact (b _ mem).trans (Nat.mul_le_mul
      ((Param.le_sup g le).trans (Nat.le_add_left _ _))
      (Nat.pow_le_pow_left (Nat.succ_le_succ sz) _))
  refine ⟨_,M.comp prep run,(clock.add cost).poly (PolyIn.self.mono ?_)⟩
  intro p
  exact (Nat.add_assoc (t p) (u (q p)) (csize (w (q p)))).le

def OnParts (A : Poset → Prop) (x : Poset) :=
  ∃ p, A p ∧ ∃ i < p.code.N, x = part p i

theorem assemble_fast (h : Fast M d (OnParts A) w) : Fast M d A (assemble w) := by
  obtain ⟨t,run,g,e,b⟩ := h
  let fee (q : Poset) := t q + csize (w q)
  let item (q : Index) := csize q + fee (part q.1 q.2)
  have solve : Within M fee w :=
    ⟨⟨t,run,PolyIn.self.mono fun _ => Nat.le_add_right _ _⟩,
      PolyIn.self.mono fun _ => Nat.le_add_left _ _⟩
  have lim (q : Index) : csize q ≤ item q := Nat.le_add_right _ _
  have one : Within M item (fun q : Index => script w q.1 q.2) := by
    have piece := Within.of_pts (Parts.pts_part (M := M)) lim
    have localRun := piece.comp solve (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
    exact ((Within.of_pts pts_members lim).pair localRun).post Parts.pts_restore
  let xs := fun p : Poset => List.range p.code.N
  let peak := fun p : Poset => maxList ((xs p).map fun i => fee (part p i))
  have bound : ByPalette d A peak := by
    refine ⟨Param.sup g,e,fun p hp => ?_⟩
    apply maxList_le
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (b _ ⟨p,hp,i,List.mem_range.mp hi,rfl⟩).trans (Nat.mul_le_mul
      (Param.le_sup g (Parts.width_part p i d))
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Parts.size_le p i)) _))
  let budget := fun p : Poset => peak p + p.code.N
  have start : Within M budget (fun p => p) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have n := start.post (pts_posetCode.comp pts_N)
  have prep : Within M budget (fun p => (p,xs p)) := start.pair (n.post (PTS.range' PTS.ident))
  have cap : PolyIn (fun p => Parts.largestCall item (p,xs p)) budget := by
    refine (prep.2.add (prep.2.add PolyIn.self)).mono fun p => ?_
    apply Nat.add_le_add_left
    apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have le : fee (part p i) ≤ peak p := le_maxList_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact Nat.add_le_add (csize_env_le (q := (p,xs p)) hi) (le.trans (Nat.le_add_right _ _))
  have ss : Within M budget (scripts w) := prep.comp (Parts.map_time one) cap
  have result : Within M budget (assemble w) :=
    (ss.post Parts.pts_colours).pair (n.pair (ss.post Parts.pts_body))
  obtain ⟨⟨u,exec,c⟩,sz⟩ := result
  exact ⟨u,exec,(bound.add (vertices_bound d A)).poly (c.add sz)⟩

theorem from_parts (h : Fast M d (OnParts A) w)
    (ok : ∀ p, A p → ∀ i < p.code.N, Fits d (part p i) (w (part p i)) (width d p)) :
    Tapes M d A id :=
  ⟨assemble w,assemble_fast h,fun p hp => ⟨_,le_rfl,assemble_spec w p d (ok p hp)⟩⟩

end HasseJump.Clique.Search.Cores
