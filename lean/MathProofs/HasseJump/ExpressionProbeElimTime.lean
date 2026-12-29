import MathProofs.HasseJump.ExpressionProbeElimScan
import MathProofs.HasseJump.CountWord

/-! # Polynomial time for the binary span test

The initial sheet can have ragged rows. Every nonempty prefix of the
scan has the original number of generators, each with exactly the
requested number of coordinates, and a query of the same width.
-/

namespace HasseJump.Clique.Search.Probe.Elim
open HasseTreedepth Param

def budget (n m : ℕ) :=
  (m * (3*n+1) + m + 1) + (3*n+1) + 1

private theorem step_size (n : ℕ) (s : Sheet) (i : ℕ) :
    csize (step n s i) ≤ budget n s.1.length := by
  let f := clearRow n i (pivot s.1 i)
  have small (r) : csize (f r) ≤ 3*n+1 := by
    have h := csize_bools (f r)
    simpa only [f,clearRow,List.length_map,List.length_range] using h
  have h := sum_map_le_of_mem (v := csize) (l := s.1.map f) (B := 3*n+1) fun r hr => by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact small u
  rw [List.length_map] at h
  change csize (s.1.map f, f s.2) ≤ _
  rw [csize_prod,csize_list (s.1.map f),List.length_map,budget]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.succ_le_succ (Nat.add_le_add_right h _)) (small s.2)) _

private theorem row_count (n : ℕ) (s : Sheet) (js : List ℕ) :
    (js.foldl (step n) s).1.length = s.1.length := by
  induction js generalizing s with
  | nil => rfl
  | cons i js ih =>
    rw [List.foldl_cons,ih]
    exact List.length_map _

theorem scan_size (n : ℕ) (s : Sheet) (js : List ℕ) :
    csize (js.foldl (step n) s) ≤ csize s + budget n s.1.length := by
  induction js using List.reverseRecOn with
  | nil => exact Nat.le_add_right _ _
  | append_singleton js j _ =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h := step_size n (js.foldl (step n) s) j
    rw [row_count] at h
    exact h.trans (Nat.le_add_left _ _)

variable {M : CostModel}

private theorem pts_clear {A : Type} [Code A] {N I : A → ℕ} {P R : A → List Bool}
    (n : PTS M N) (i : PTS M I) (p : PTS M P) (r : PTS M R) :
    PTS M fun a => clearRow (N a) (I a) (P a) (R a) := by
  have x : PTS M fun q : A × ℕ => (R q.1).getD q.2 false :=
    PTS.getD' (pts_up r) PTS.snd false
  have y : PTS M fun q : A × ℕ => (P q.1).getD q.2 false :=
    PTS.getD' (pts_up p) PTS.snd false
  have z := PTS.getD' r i false
  exact PTS.map₂ (F := fun a j =>
    bif (R a).getD (I a) false && (P a).getD j false then !((R a).getD j false)
    else (R a).getD j false) n.range' (PTS.cond' ((pts_up z).and' y) x.not' x)

private theorem pts_step :
    PTS M fun q : ℕ × Sheet × ℕ => step q.1 q.2.1 q.2.2 := by
  have n : PTS M fun q : ℕ × Sheet × ℕ => q.1 := PTS.fst
  have i : PTS M fun q : ℕ × Sheet × ℕ => q.2.2 := PTS.snd.snd'
  have rows : PTS M fun q : ℕ × Sheet × ℕ => q.2.1.1 := PTS.snd.fst'.fst'
  have p : PTS M fun q : ℕ × Sheet × ℕ => pivot q.2.1.1 q.2.2 :=
    PTS.getD' (PTS.filter₂ (P := fun (q : ℕ × Sheet × ℕ) (r : List Bool) => r.getD q.2.2 false)
      rows (PTS.getD' PTS.snd (pts_up i) false)) (PTS.const 0) []
  exact (PTS.map₂ (F := fun q : ℕ × Sheet × ℕ => clearRow q.1 q.2.2 (pivot q.2.1.1 q.2.2))
    rows (pts_clear (pts_up n) (pts_up i) (pts_up p) PTS.snd)).pair
      (pts_clear n i p PTS.snd.fst'.snd')

theorem pts_run : PTS M fun q : ℕ × Sheet => run q.1 q.2 := by
  have n : PTS M fun q : ℕ × Sheet => q.1 := PTS.fst
  have s : PTS M fun q : ℕ × Sheet => q.2 := PTS.snd
  have width : PolyIn (fun q : ℕ × Sheet => q.1) csize :=
    n.2.mono fun q => Nat.le_succ q.1
  have m : PolyIn (fun q : ℕ × Sheet => q.2.1.length) csize :=
    s.fst'.2.mono fun q => length_le_csize q.2.1
  have b := ((PolyIn.const 3).mul width).add (PolyIn.const 1)
  have cap : PolyIn (fun q : ℕ × Sheet => csize q.2 + budget q.1 q.2.1.length) csize :=
    s.2.add (((((m.mul b).add m).add (PolyIn.const 1)).add b).add (PolyIn.const 1))
  exact CountWord.pts_fold step pts_step n s n.range' cap fun q j _ =>
    scan_size q.1 q.2 ((List.range q.1).take j)

theorem pts_contains : PTS M contains := by
  have n : PTS M fun q : ℕ × Sheet => q.1 := PTS.fst
  have test : PTS M fun a : (ℕ × Sheet) × ℕ => !((run a.1.1 a.1.2).2.getD a.2 false) :=
    (PTS.getD' (pts_up (pts_run (M := M)).snd') PTS.snd false).not'
  exact pts_allB n.range' test

end HasseJump.Clique.Search.Probe.Elim
