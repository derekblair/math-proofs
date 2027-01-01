import MathProofs.HasseJump.BagDetourPanel

/-! # Width search with a potentially inconsistent directory

Every returned tape is checked on the order. Completeness uses only a
covering subfamily, so padding with incompatible rows is harmless.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset BagTree Transfer.Traversal

def table (P : Poset) (W : Directory) (k j : ℕ) : Bank :=
  (nextBank P k (District.panel P W))^[j] []

def run (P : Poset) (W : Directory) (k : ℕ) : Tape :=
  pick (shortBit P k) (table P W k (P.code.N+1))

def accepts (P : Poset) (W : Directory) (k : ℕ) := shortBit P k (run P W k)

variable {P : Poset} {W : Directory} {k j : ℕ}
  {T : Decomposition (HasseAdj P.code.rel) k} {S B : Finset (Fin P.code.N)}

private theorem retain_row (allRows : Covers T W) (f : Frame T S B)
    {U : BagTree (Fin P.code.N)} (h : Witness P k S B U)
    (m : write Fin.val U ∈ pool (key S B).2 (table P W k j)) :
    ∃ R, write Fin.val R ∈ table P W k (j+1) ∧ Witness P k S B R := by
  have ok := (cellBit_iff P k S B _).mpr ⟨U,rfl,h⟩
  obtain ⟨R,eq,valid⟩ := (cellBit_iff P k S B _).mp (pick_pass m ok)
  refine ⟨R,?_,valid⟩
  rw [table,Function.iterate_succ_apply',nextBank]
  exact List.mem_map.mpr ⟨key S B,f.key_mem allRows,eq⟩

theorem present (allRows : Covers T W) (f : Frame T S B) (room : S.card < j) :
    ∃ U, write Fin.val U ∈ table P W k j ∧ Witness P k S B U := by
  induction j generalizing S B with
  | zero => omega
  | succ j ih =>
    have small : (row B).length ≤ k+1 := (row_length B).le.trans (Profile.clique_bound T f.cl)
    rcases S.eq_empty_or_nonempty with e | hn
    · subst S
      refine retain_row (j := j) (U := .tip (row B)) allRows f ⟨?_,rfl,?_,?_⟩ (pool_tip _ _)
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      · rintro (_ | ⟨a,p⟩)
        · exact small
        · exact Nat.zero_le _
      · simp [write]
    obtain ⟨D,sub,z,zd,C,zc,cap,cross,left,right⟩ := split f hn
    obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
      f.sep sub zd zc cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
    change S.card = (D.erase z).card + (S \ D).card + 1 at count
    obtain ⟨l,ml,hl⟩ := ih left (by omega)
    obtain ⟨r,mr,hr⟩ := ih right (by omega)
    refine retain_row (j := j) (U := .fork (row B) l r) allRows f ⟨?_,rfl,?_,?_⟩ ?_
    · refine CoversRegion.fork (X := B) (L := D.erase z ∪ C) (R := (S \ D) ∪ B)
        (row_nd B) (row_set B) subset_union_right cover meet edges hl.full ?_ hr.full ?_
      · intro x hx
        rw [hl.root,← List.mem_toFinset,row_set]
        exact atLeft x hx
      · intro x hx
        rw [hr.root,← List.mem_toFinset,row_set]
        exact (mem_inter.mp hx).2
    · rintro (_ | ⟨a,p⟩)
      · exact small
      cases a
      · exact hl.small p
      · exact hr.small p
    · rw [write,List.length_append,List.length_append,List.length_singleton,hl.length,hr.length]
      omega
    · exact pool_fork _ ml mr (by rw [hl.length]; omega) (by rw [hr.length]; omega)

theorem sound (yes : accepts P W k = true) : treewidth (HasseAdj P.code.rel) ≤ k :=
  (treewidth_le_iff P k).mpr ⟨run P W k,yes⟩

theorem complete (allRows : Covers T W) : accepts P W k = true := by
  obtain ⟨U,m,h⟩ := present (j := P.code.N+1) allRows (root T) (by simp)
  refine pick_pass (p := shortBit P k) m ?_
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff]
  exact ⟨by simpa using h.length,U,rfl,by simpa using h.full,h.small⟩

/-- Coverage is needed only at feasible budgets. -/
theorem decision (generate : Poset → ℕ → Directory)
    (ready : ∀ Q : Poset, ∀ i, treewidth (HasseAdj Q.code.rel) ≤ i →
      ∃ D : Decomposition (HasseAdj Q.code.rel) i, Covers D (generate Q i))
    (Q : Poset) (i : ℕ) :
    accepts Q (generate Q i) i = true ↔ treewidth (HasseAdj Q.code.rel) ≤ i := by
  refine ⟨fun yes => sound yes,fun le => ?_⟩
  obtain ⟨_,allRows⟩ := ready Q i le
  exact complete allRows

def report (P : Poset) (W : Directory) (k : ℕ) : Solution :=
  (jumpResult P,guess P.code,k,run P W k)

theorem checked (allRows : Covers T W) (best : k = treewidth (HasseAdj P.code.rel))
    {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) :
    Incidence.Coded.Review.check d (P,report P W k) = ((true,true),true) ∧
      (report P W k).2.2.2.length = 2*P.code.N+1 := by
  have yes := complete allRows
  rw [accepts,shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff] at yes
  obtain ⟨len,U,code,valid⟩ := yes
  have upper : width (run P W k) ≤ k := by rw [code,width_le]; exact valid.small
  have real : BagTree.Valid (HasseAdj P.code.rel) U (width (run P W k)) :=
    ⟨valid.full,(width_le Fin.val U _).mp (congrArg width code).ge⟩
  have lower := best.le.trans
    (Nat.sInf_le (s := {i | TreewidthLE (HasseAdj P.code.rel) i}) real.treewidth)
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  refine ⟨(Incidence.Coded.Review.both_iff P _ ok).mpr ⟨?_,rfl,best⟩,?_⟩
  · rw [solutionBit,Bool.and_eq_true,reportBit_iff]
    exact ⟨jumpResult_checked P,⟨le_antisymm upper lower,U,code,valid⟩,
      ⟨(guess_spec P).1.trans best.ge,best.le.trans hi,len.le⟩,rfl⟩
  exact len

end HasseJump.Frontier.Exact.Corridor
