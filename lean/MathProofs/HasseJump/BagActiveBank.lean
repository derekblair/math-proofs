import MathProofs.HasseJump.BagActiveRows
import MathProofs.HasseJump.BagTable

/-! # A ternary table indexed only by vertices incident to covers

All cell tests still use the original order. At a split both unions of
interior and boundary stay inside the parent union, so neither child
needs any other key.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param Finset BagTree

def table (P : Poset) (k j : ℕ) : Bank :=
  (nextBank P k (assignments (vertices P)))^[j] []

theorem table_length (P : Poset) (k j : ℕ) :
    (table P k (j+1)).length = 3^(vertices P).length := by
  rw [table,Function.iterate_succ_apply',nextBank,List.length_map,assignments_length]

variable {P : Poset} {k j : ℕ} {S B : Finset (Fin P.code.N)}

private theorem keep (d : Disjoint S B) (sub : S ∪ B ⊆ support P)
    {T : BagTree (Fin P.code.N)} (h : Witness P k S B T)
    (m : write Fin.val T ∈ pool (key S B).2 (table P k j)) :
    ∃ U, write Fin.val U ∈ table P k (j+1) ∧ Witness P k S B U := by
  have ok := (cellBit_iff P k S B _).mpr ⟨T,rfl,h⟩
  obtain ⟨U,eq,valid⟩ := (cellBit_iff P k S B _).mp (pick_pass m ok)
  refine ⟨U,?_,valid⟩
  rw [table,Function.iterate_succ_apply',nextBank]
  exact List.mem_map.mpr ⟨key S B,key_in P d sub,eq⟩

private theorem atRoot {x : Fin P.code.N} (m : x ∈ B) : x ∈ row B := by
  rw [← List.mem_toFinset,row_set]
  exact m

theorem present [DecidableRel (HasseAdj P.code.rel)]
    {r : Fin P.code.N → Fin P.code.N → Bool}
    (h : Frontier.Valid (HasseAdj P.code.rel) r k) (rounds : ℕ)
    (I C : Finset (Fin P.code.N)) (z : Zone (HasseAdj P.code.rel) r k I C)
    (sub : I ∪ C ⊆ support P) (room : I.card < rounds) :
    ∃ T, write Fin.val T ∈ table P k rounds ∧ Witness P k I C T := by
  induction rounds generalizing I C with
  | zero => omega
  | succ j ih =>
    have small : (row C).length ≤ k+1 := by rw [row_length]; exact z.small
    rcases I.eq_empty_or_nonempty with e | hn
    · subst I
      refine keep (P := P) (k := k) (j := j) (T := .tip (row C)) z.sep sub
        ⟨?_,rfl,?_,?_⟩ (pool_tip _ _)
      · rw [empty_union]
        exact CoversRegion.tip (row_nd C) (row_set C)
      · rintro (_ | ⟨a,p⟩)
        · exact small
        · exact Nat.zero_le _
      · simp [write]
    obtain ⟨A,R,F,za,zr,count,cover,meet,atLeft,edges⟩ := Exact.split h z hn
    have children : (A ∪ F) ∪ (R ∪ C) ⊆ support P := by rw [cover]; exact sub
    obtain ⟨l,ml,hl⟩ := ih A F za (subset_union_left.trans children) (by omega)
    obtain ⟨u,mu,hu⟩ := ih R C zr (subset_union_right.trans children) (by omega)
    refine keep (P := P) (k := k) (j := j) (T := .fork (row C) l u) z.sep sub
      ⟨?_,rfl,?_,?_⟩ ?_
    · refine CoversRegion.fork (X := C) (L := A ∪ F) (R := R ∪ C)
        (row_nd C) (row_set C) subset_union_right cover meet edges hl.full ?_ hu.full ?_
      · intro x hx
        rw [hl.root]
        exact atRoot (P := P) (atLeft x hx)
      · intro x hx
        rw [hu.root]
        exact atRoot (P := P) (mem_inter.mp hx).2
    · rintro (_ | ⟨a,p⟩)
      · exact small
      cases a
      · exact hl.small p
      · exact hu.small p
    · rw [write,List.length_append,List.length_append,List.length_singleton,hl.length,hu.length]
      omega
    · exact pool_fork _ ml mu (by rw [hl.length]; omega) (by rw [hu.length]; omega)

theorem core (h : TreewidthLE (HasseAdj P.code.rel) k) :
    ∃ T, write Fin.val T ∈ table P k ((vertices P).length+1) ∧
      Witness P k (support P) ∅ T := by
  classical
  obtain ⟨r,hr,z⟩ := separate P h
  exact present hr _ _ _ z (by simp) (by rw [vertices_length]; omega)

end HasseJump.Frontier.Exact.Active
