import MathProofs.HasseJump.BagIncidenceTapeSpace

/-! # A minimum-width tape using only height-two decision calls

The small case runs the existing fixed-cutoff solver. Otherwise the
numerical stack uses the final accepted pairs with no further queries.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param Finset BagTree Completion

variable {d : Question → Bool} {M : CostModel} {b : ℕ → ℕ} {t : Question → ℕ}

theorem write_eq (P : Poset) (m : Saved)
    (len : (write Fin.val (Completion.tree P (current P m) (P.code.N+1) univ ∅)).length =
      2*P.code.N+1) :
    writeTape P m = write Fin.val (Completion.tree P (current P m) (P.code.N+1) univ ∅) := by
  have full : Slices.names P univ = List.range P.code.N := by
    simp [Slices.names,row,listing,List.map_coe_finRange_eq_range]
  have empty : Slices.names P ∅ = [] := by simp [Slices.names,row,listing]
  have h := walk P m (P.code.N+1) le_rfl univ ∅ [] []
  dsimp only at h
  rw [len,job,full,empty,List.append_nil] at h
  exact congrArg Prod.snd h

def finish (q : Poset × ℕ × Saved) : ℕ × Tape :=
  bif decide (q.2.1 ≤ 1) then Atoms.bestTape q.1 1 else (q.2.1,writeTape q.1 q.2.2)

def recover (d : Question → Bool) (P : Poset) := finish (P,result d P)

theorem recover_spec (ok : Correct d) (P : Poset) :
    let a := recover d P
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      width a.2 = a.1 ∧ ∃ T : BagTree (Fin P.code.N),
        readFin P.code.N a.2 = some T ∧ BagTree.Valid (HasseAdj P.code.rel) T a.1 := by
  have eq : (result d P).1 = treewidth (HasseAdj P.code.rel) := value_eq ok P
  by_cases low : (result d P).1 ≤ 1
  · have same : recover d P = Atoms.bestTape P 1 := by
      change (bif decide ((result d P).1 ≤ 1) then Atoms.bestTape P 1
        else ((result d P).1,writeTape P (result d P).2)) = _
      rw [decide_eq_true low,Bool.cond_true]
    rw [same]
    exact Atoms.bestTape_spec P 1 (eq.ge.trans low)
  · let T := Completion.tree P (current P (result d P).2) (P.code.N+1) univ ∅
    obtain ⟨valid,len⟩ := tape_spec P ok (by omega)
    have same : recover d P = ((result d P).1,write Fin.val T) := by
      change (bif decide ((result d P).1 ≤ 1) then Atoms.bestTape P 1
        else ((result d P).1,writeTape P (result d P).2)) = _
      rw [decide_eq_false low,Bool.cond_false,write_eq P _ len]
    have le : width (write Fin.val T) ≤ (result d P).1 :=
      (BagTree.width_le Fin.val T _).mpr valid.small
    have real : BagTree.Valid (HasseAdj P.code.rel) T (width (write Fin.val T)) :=
      ⟨valid.full,(BagTree.width_le Fin.val T _).mp le_rfl⟩
    have lo := eq.le.trans
      (Nat.sInf_le (s := {k | TreewidthLE (HasseAdj P.code.rel) k}) real.treewidth)
    rw [same]
    exact ⟨eq,len,le_antisymm le lo,T,(readFin_iff _ T).mpr rfl,valid⟩

theorem pts_finish : PTS M finish := by
  have a : PTS M fun P : Poset => Atoms.largest P 1 + 2 :=
    (Atoms.pts_largest PTS.ident (PTS.const 1)).add (PTS.const 2)
  have small : PTS M fun P : Poset => Atoms.bestTape P 1 :=
    Atoms.pts_bestTape PTS.ident (PTS.const 1) ((a.pow 2).2.mono fun P => by
      rw [csize_nat]
      exact Nat.le_succ _)
  have high : PTS M fun q : Poset × ℕ × Saved => writeTape q.1 q.2.2 :=
    (PTS.fst.pair PTS.snd.snd').comp pts_writeTape
  exact PTS.cond' (PTS.le' PTS.snd.fst' (PTS.const 1)) (PTS.fst.comp small)
    (PTS.snd.fst'.pair high)

theorem recover_time (ok : Correct d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (recover d) u ∧
      PolyIn u (fun P => b (treewidth (HasseAdj P.code.rel)) + P.code.N) := by
  obtain ⟨_,solve,hv⟩ := result_time ok mono run cost
  obtain ⟨i,copy⟩ := M.ident (α := Poset)
  obtain ⟨_,post,hp⟩ := (pts_finish (M := M)).1
  let scale := fun P : Poset => b (treewidth (HasseAdj P.code.rel)) + P.code.N
  have n : PolyIn (fun P : Poset => P.code.N) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have input := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have val : PolyIn (fun P => csize (value d P)) scale := by
    simp only [csize_nat,value_eq ok]
    exact (n.mono Atoms.width_size).add (PolyIn.const 1)
  have size : PolyIn (fun P => csize (P,value d P)) scale :=
    (input.add val).add (PolyIn.const 1)
  have fill : PolyIn (fun P => csize (complete d (P,value d P))) scale :=
    (PolyIn.comp (f := fun P => (P,value d P)) (pts_jobs (M := M)).2 size).mono
      fun P => saved_size d (P,value d P) (jobs (P,value d P))
  have used : PolyIn (fun P => csize (P,result d P)) scale :=
    (input.add ((val.add fill).add (PolyIn.const 1))).add (PolyIn.const 1)
  have pipeline := M.comp (M.pair copy solve) post
  exact ⟨_,pipeline,((PolyIn.const i).add hv).add
    (PolyIn.comp (f := fun P => (P,result d P)) hp used)⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
