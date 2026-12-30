import MathProofs.HasseJump.AnnotationRouteCost

/-! # Polynomial preparation of the two auxiliary lists

Only the colour stack enters a new block. This prevents a polynomial
bound for a single step from iterating on its own output.
-/

namespace HasseJump.Clique.Verifier.Routes
open HasseTreedepth Param
open Slots.Syntax.Compiler (pts_annotate)
open Slots.Syntax.Orientation (Stack mass growth stackLimit blockLimit argument room
  advance_size poly_room)

theorem blocks_size {c d m : ℕ}
    (lim : ∀ q : Env × Stack × Slots.Syntax.Compiler.Node, csize (block q.1 q.2.1 q.2.2) ≤ c * (csize q + 1)^d)
    (e : Env) (xs : List Slots.Syntax.Compiler.Node) (he : csize e ≤ m) (len : xs.length ≤ m)
    (small : ∀ a ∈ xs, csize a ≤ m) :
    let s := xs.foldl (step e) ([],[])
    mass s.1 ≤ xs.length ∧ csize s.1 ≤ 1 + xs.length * growth m ∧
      csize s.2 ≤ 1 + xs.length * blockLimit c d m := by
  induction xs using List.reverseRecOn with
  | nil => simp [mass]
  | append_singleton xs a ih =>
    rw [List.length_append,List.length_singleton] at len
    have n : xs.length ≤ m := by omega
    have ha := small a (List.mem_append.mpr (Or.inr List.mem_cons_self))
    let s := xs.foldl (step e) ([],[])
    obtain ⟨count,fs,out⟩ := ih n (fun i hi => small i (List.mem_append.mpr (Or.inl hi)))
    have bound : csize s.1 ≤ stackLimit m :=
      fs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _)
    have req : csize (e,s.1,a) ≤ argument m := by
      rw [csize_prod,csize_prod s.1 a,argument]
      omega
    have blockBound : csize (block e s.1 a) ≤ blockLimit c d m :=
      (lim (e,s.1,a)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ req) _))
    obtain ⟨inc,space⟩ := advance_size s.1 a (count.trans n) ha
    have app := csize_append s.2 (block e s.1 a)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,Nat.succ_mul]
    refine ⟨inc.trans (Nat.succ_le_succ count),?_,?_⟩
    · rw [← Nat.add_assoc 1 (xs.length * growth m) (growth m)]
      exact space.trans (Nat.add_le_add_right fs _)
    · change csize (s.2 ++ block e s.1 a) ≤ _
      have prev : csize s.2 ≤ 1 + xs.length * blockLimit c d m := out
      omega

variable {M : CostModel}

theorem pts_blocks :
    PTS M fun q : Env × List Slots.Syntax.Compiler.Node => q.2.foldl (step q.1) ([],[]) := by
  obtain ⟨c,d,lim⟩ := (pts_block (M := M)).2
  have roomPoly : PolyIn (fun q : Env × List Slots.Syntax.Compiler.Node => room c d (csize q)) csize :=
    PolyIn.comp (f := csize) (poly_room c d) PolyIn.self
  refine pts_foldl_gen pts_step PTS.fst (PTS.const ([],[])) PTS.snd roomPoly ?_
  intro q i _
  have len : (q.2.take i).length ≤ csize q := by
    rw [List.length_take]
    exact (min_le_right _ _).trans ((length_le_csize _).trans (csize_snd_le q))
  obtain ⟨_,fs,out⟩ := blocks_size lim q.1 (q.2.take i) (csize_fst_le q) len
    (fun _ h => (csize_le_of_mem (List.mem_of_mem_take h)).trans (csize_snd_le q))
  have bound := fs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  have written := out.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  exact Nat.add_le_add_right (Nat.add_le_add bound written) 1


theorem pts_emit : PTS M emit :=
  ((PTS.fst.pair (PTS.snd.comp pts_annotate).snd').comp pts_blocks).snd'

theorem pts_generate : PTS M generate :=
  (PTS.fst.fst'.pair pts_emit).comp pts_read

end HasseJump.Clique.Verifier.Routes
