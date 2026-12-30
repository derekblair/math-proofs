import MathProofs.HasseJump.BagPairsSplit

/-! # Completeness after omitting the forced leaves -/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset BagTree
open Slices (Frame part entrance)

variable {P : Poset} {K k j : ℕ} {S B : Finset (Fin P.code.N)}

private theorem keep (key_ok : key S B ∈ keys P K)
    {T : BagTree (Fin P.code.N)} (h : Witness P k S B T)
    (m : write Fin.val T ∈ pool (key S B).2 (table P K k j)) :
    ∃ U, write Fin.val U ∈ table P K k (j+1) ∧ Witness P k S B U := by
  have ok := (cellBit_iff P k S B _).mpr ⟨T,rfl,h⟩
  obtain ⟨U,eq,valid⟩ := (cellBit_iff P k S B _).mp (pick_pass m ok)
  refine ⟨U,?_,valid⟩
  rw [table,Function.iterate_succ_apply',nextBank]
  exact List.mem_map.mpr ⟨key S B,key_ok,eq⟩

private theorem atRoot {x : Fin P.code.N} (m : x ∈ B) : x ∈ row B := by
  rw [← List.mem_toFinset,row_set]
  exact m

theorem present [DecidableRel (HasseAdj P.code.rel)] (le : k ≤ K)
    {r : Fin P.code.N → Fin P.code.N → Bool}
    (h : Frontier.Valid (HasseAdj P.code.rel) r k)
    (bottom : ∀ x y, r x y → Leaf P K y → x = y) (rounds : ℕ)
    (I C : Finset (Fin P.code.N)) (z : Frame P K k r I C)
    (loc : Located P K I C) (room : I.card < rounds) :
    ∃ T, write Fin.val T ∈ table P K k rounds ∧ Witness P k I C T := by
  induction rounds generalizing I C with
  | zero => omega
  | succ j ih =>
    have small : (row C).length ≤ k+1 := by rw [row_length]; exact z.small
    have kin := located_key P K I C loc (z.small.trans (Nat.succ_le_succ le))
    rcases I.eq_empty_or_nonempty with e | hn
    · subst I
      refine keep (P := P) (k := k) (j := j) (T := .tip (row C)) kin
        ⟨?_,rfl,?_,?_⟩ (pool_tip _ _)
      · rw [empty_union]
        exact CoversRegion.tip (row_nd C) (row_set C)
      · rintro (_ | ⟨a,p⟩)
        · exact small
        · exact Nat.zero_le _
      · simp [write]
    obtain ⟨i,hi,ne,sub,zr,lr⟩ := first_part z loc hn
    obtain ⟨v,hv,F,hf,cap,za,cross⟩ := entrance h le z hi ne sub
    have retain (y) (m : y ∈ C) (leaf : Leaf P K y) : False := by
      have eq := bottom v y (z.above v (sub hv) y m) leaf
      exact disjoint_left.mp z.sep (sub hv) (eq.symm ▸ m)
    have la := locate_left hi sub loc (z.small.trans (Nat.succ_le_succ le)) retain hv hf cap
    let A := (part P C i).erase v
    let R := I \ part P C i
    obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
      z.sep sub hv hf cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
    change I.card = A.card + R.card + 1 at count
    obtain ⟨l,ml,hl⟩ := ih A F za la (by omega)
    obtain ⟨u,mu,hu⟩ := ih R C zr lr (by omega)
    refine keep (P := P) (k := k) (j := j) (T := .fork (row C) l u) kin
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

end HasseJump.Frontier.Exact.Pairs
