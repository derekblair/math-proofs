import MathProofs.HasseJump.BagSlicesSplit

/-! # Completeness of the two-boundary table -/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Finset BagTree

theorem parts {V : Type} [DecidableEq V] {G : V → V → Prop}
    {S D B C : Finset V} {z : V} (dis : Disjoint S B) (sub : D ⊆ S)
    (zd : z ∈ D) (zc : z ∈ C) (cap : C ⊆ insert z B)
    (cross : ∀ x ∈ D, ∀ y, y ∉ D → G x y ∨ G y x → y ∈ C) :
    let A := D.erase z
    let R := S \ D
    S.card = A.card + R.card + 1 ∧ (A ∪ C) ∪ (R ∪ B) = S ∪ B ∧
      (A ∪ C) ∩ (R ∪ B) ⊆ B ∧ (∀ x ∈ (A ∪ C) ∩ B, x ∈ C) ∧
      (∀ x ∈ S ∪ B, ∀ y ∈ S ∪ B, G x y →
        (x ∈ A ∪ C ∧ y ∈ A ∪ C) ∨ (x ∈ R ∪ B ∧ y ∈ R ∪ B)) := by
  let A := D.erase z
  let R := S \ D
  have left : D ⊆ A ∪ C := by
    intro x hx
    by_cases e : x = z
    · subst x
      exact mem_union_right _ zc
    exact mem_union_left _ (mem_erase.mpr ⟨e,hx⟩)
  have right (x : V) (hx : x ∈ S ∪ B) (no : x ∉ D) : x ∈ R ∪ B :=
    (mem_union.mp hx).elim (fun m => mem_union_left _ (mem_sdiff.mpr ⟨m,no⟩))
      (fun m => mem_union_right _ m)
  have bound : A ∪ C ⊆ D ∪ B := union_subset
    (fun _ h => mem_union_left _ (mem_of_mem_erase h)) (by
      intro y hy
      exact (mem_insert.mp (cap hy)).elim (fun e => mem_union_left _ (e.symm ▸ zd))
        (mem_union_right _))
  have neighbour (x : V) (hx : x ∈ D) (y : V) (e : G x y ∨ G y x) : y ∈ A ∪ C := by
    by_cases hy : y ∈ D
    · exact left hy
    exact mem_union_right _ (cross x hx y hy e)
  refine ⟨?_,Subset.antisymm ?_ ?_,?_,?_,?_⟩
  · change S.card = (D.erase z).card + (S \ D).card + 1
    rw [card_sdiff_of_subset sub]
    have := card_erase_add_one zd
    have := card_le_card sub
    omega
  · exact union_subset (bound.trans (union_subset (sub.trans subset_union_left)
      subset_union_right)) (union_subset (sdiff_subset.trans subset_union_left)
        subset_union_right)
  · intro x hx
    by_cases dx : x ∈ D
    · exact mem_union_left _ (left dx)
    exact mem_union_right _ (right x hx dx)
  · intro x hx
    obtain ⟨l,r⟩ := mem_inter.mp hx
    rcases mem_union.mp r with m | m
    · exact (mem_union.mp (bound l)).resolve_left (mem_sdiff.mp m).2
    exact m
  · intro x hx
    obtain ⟨l,b⟩ := mem_inter.mp hx
    exact (mem_union.mp l).resolve_left fun a =>
      disjoint_left.mp dis (sub (mem_of_mem_erase a)) b
  · intro x hx y hy e
    by_cases dx : x ∈ D
    · exact .inl ⟨left dx,neighbour x dx y (.inl e)⟩
    by_cases dy : y ∈ D
    · exact .inl ⟨neighbour y dy x (.inr e),left dy⟩
    exact .inr ⟨right x hx dx,right y hy dy⟩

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
    (h : Frontier.Valid (HasseAdj P.code.rel) r k) (rounds : ℕ)
    (I C : Finset (Fin P.code.N)) (z : Frame P K k r I C)
    (room : I.card < rounds) :
    ∃ T, write Fin.val T ∈ table P K k rounds ∧ Witness P k I C T := by
  induction rounds generalizing I C with
  | zero => omega
  | succ j ih =>
    have small : (row C).length ≤ k+1 := by rw [row_length]; exact z.small
    have kin := indexed_key P K I C z.index (z.small.trans (Nat.succ_le_succ le))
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
    obtain ⟨i,hi,ne,sub,zr⟩ := first_part z hn
    obtain ⟨v,hv,F,hf,cap,za,cross⟩ := entrance h le z hi ne sub
    let A := (part P C i).erase v
    let R := I \ part P C i
    obtain ⟨count,cover,meet,atLeft,edges⟩ := parts (G := HasseAdj P.code.rel)
      z.sep sub hv hf cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
    change I.card = A.card + R.card + 1 at count
    obtain ⟨l,ml,hl⟩ := ih A F za (by omega)
    obtain ⟨u,mu,hu⟩ := ih R C zr (by omega)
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

end HasseJump.Frontier.Exact.Slices
