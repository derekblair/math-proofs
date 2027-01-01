import MathProofs.HasseJump.BagTable

/-! # Completeness of the table from an arbitrary width witness

The forest is used only in the proof. Its zones need not be identified
by the program. Each child can be replaced by the first successful tape
at the same key, regardless of the order of its internal vertices.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Finset BagTree

variable (P : Poset) (k : ℕ)

private theorem atRoot {B : Finset (Fin P.code.N)} {x : Fin P.code.N} (m : x ∈ B) :
    x ∈ row B := by
  rw [← List.mem_toFinset,row_set]
  exact m

theorem zone_present [DecidableRel (HasseAdj P.code.rel)]
    {r : Fin P.code.N → Fin P.code.N → Bool}
    (h : Frontier.Valid (HasseAdj P.code.rel) r k) (j : ℕ)
    (S B : Finset (Fin P.code.N)) (z : Zone (HasseAdj P.code.rel) r k S B)
    (room : S.card < j) :
    ∃ T, write Fin.val T ∈ bank P k j ∧ Witness P k S B T := by
  induction j generalizing S B with
  | zero => omega
  | succ j ih =>
    have small : (row B).length ≤ k+1 := by rw [row_length]; exact z.small
    rcases S.eq_empty_or_nonempty with e | hn
    · subst S
      refine retain (P := P) (k := k) (j := j) (T := .tip (row B)) z.sep ⟨?_,rfl,?_,?_⟩ (pool_tip _ _)
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      · rintro (_ | ⟨a,p⟩)
        · exact small
        · exact Nat.zero_le _
      · simp [write]
    obtain ⟨A,R,C,za,zr,count,cover,meet,atLeft,edges⟩ := Exact.split h z hn
    obtain ⟨l,ml,hl⟩ := ih A C za (by omega)
    obtain ⟨u,mu,hu⟩ := ih R B zr (by omega)
    refine retain (P := P) (k := k) (j := j) (T := .fork (row B) l u) z.sep ⟨?_,rfl,?_,?_⟩ ?_
    · refine CoversRegion.fork (X := B) (L := A ∪ C) (R := R ∪ B)
        (row_nd B) (row_set B) subset_union_right cover meet edges hl.full ?_ hu.full ?_
      · intro x hx
        rw [hl.root]
        exact atRoot P (atLeft x hx)
      · intro x hx
        rw [hu.root]
        exact atRoot P (mem_inter.mp hx).2
    · rintro (_ | ⟨a,p⟩)
      · exact small
      cases a
      · exact hl.small p
      · exact hu.small p
    · rw [write,List.length_append,List.length_append,List.length_singleton,hl.length,hu.length]
      omega
    · exact pool_fork _ ml mu (by rw [hl.length]; omega) (by rw [hu.length]; omega)

def probe : Tape := pick (shortBit P k) (bank P k (P.code.N+1))

theorem probe_pass (h : TreewidthLE (HasseAdj P.code.rel) k) :
    shortBit P k (probe P k) = true := by
  classical
  obtain ⟨D⟩ := h
  obtain ⟨r,hr⟩ := Frontier.complete _ k D
  have z : Zone (HasseAdj P.code.rel) r k univ ∅ :=
    ⟨by simp,by simp,fun _ _ y _ => mem_univ y,fun _ _ y no => (no (mem_univ y)).elim⟩
  obtain ⟨T,m,hT⟩ := zone_present P k hr (P.code.N+1) univ ∅ z (by simp)
  refine pick_pass m ?_
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff]
  exact ⟨by simpa using hT.length,T,rfl,by simpa using hT.full,hT.small⟩

theorem probe_iff :
    shortBit P k (probe P k) = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  ⟨fun ok => (treewidth_le_iff P k).mpr ⟨_,ok⟩,
    fun le => probe_pass P k ((shortBit_iff P k).mp ((treewidth_le_iff P k).mp le))⟩

end HasseJump.Frontier.Exact
