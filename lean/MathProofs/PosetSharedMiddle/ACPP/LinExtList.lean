import MathProofs.PosetSharedMiddle.ACPP.ListExt
import MathProofs.PosetSharedMiddle.Statement

/-!
# Linear extensions as lists

`LinExt β` (`Statement.lean`) represents a linear extension of a finite poset `β` by the
position of each element. `LinExt.toList L` lists the elements in the order of `L`, and
`linExtEquiv` identifies `LinExt β` with the lists of `listExts univ` (`ListExt.lean`).

* `natCard_linExt_eq`: counting linear extensions as lists.
* `LinExt.idxOf_toList`, `LinExt.reverse_take_getElem?`, `LinExt.drop_getElem?`: positions in
  `L` are indices in `L.toList`, and the elements before and after a position are the prefix
  and the suffix of the list.
-/

namespace PosetSharedMiddle

open Finset

variable {β : Type} [PartialOrder β] [Fintype β] [DecidableEq β] [DecidableLT β]

/-- The elements of `β` in the order of the linear extension `L`. -/
def LinExt.toList (L : LinExt β) : List β :=
  List.ofFn fun k => L.1.symm k

omit [DecidableEq β] [DecidableLT β] in
theorem LinExt.length_toList (L : LinExt β) : L.toList.length = Fintype.card β :=
  List.length_ofFn

omit [DecidableEq β] [DecidableLT β] in
theorem LinExt.getElem_toList (L : LinExt β) {k : ℕ} (hk : k < L.toList.length) :
    L.toList[k] = L.1.symm ⟨k, by rw [← L.length_toList]; exact hk⟩ :=
  List.getElem_ofFn ..

omit [DecidableEq β] [DecidableLT β] in
theorem LinExt.getElem?_toList_eq_some (L : LinExt β) {k : ℕ} {w : β} :
    L.toList[k]? = some w ↔ (L.1 w : ℕ) = k := by
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hk, h⟩
    rw [LinExt.getElem_toList] at h
    rw [← h, Equiv.apply_symm_apply]
  · intro h
    refine ⟨by rw [LinExt.length_toList]; have := (L.1 w).isLt; omega, ?_⟩
    rw [LinExt.getElem_toList, Equiv.symm_apply_eq]
    exact Fin.ext h.symm

omit [DecidableLT β] in
theorem LinExt.idxOf_toList (L : LinExt β) (w : β) : L.toList.idxOf w = (L.1 w : ℕ) := by
  have hn : L.toList.Nodup := List.nodup_ofFn.2 L.1.symm.injective
  have hk : (L.1 w : ℕ) < L.toList.length := by rw [LinExt.length_toList]; exact (L.1 w).isLt
  have hget : L.toList[(L.1 w : ℕ)] = w := by
    rw [LinExt.getElem_toList]
    exact L.1.symm_apply_apply w
  have := hn.idxOf_getElem _ hk
  rwa [hget] at this

theorem LinExt.toList_mem (L : LinExt β) : L.toList ∈ listExts (univ : Finset β) := by
  refine mem_listExts.2 ⟨List.nodup_ofFn.2 L.1.symm.injective,
    fun a => ⟨fun _ => mem_univ a, fun _ => List.mem_ofFn.2 ⟨L.1 a, L.1.symm_apply_apply a⟩⟩,
    List.pairwise_ofFn.2 fun i j hij hlt => ?_⟩
  have := L.2 hlt
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact lt_asymm hij this

theorem length_of_mem_listExts_univ {l : List β} (hl : l ∈ listExts (univ : Finset β)) :
    l.length = Fintype.card β := by
  obtain ⟨hn, hm, -⟩ := mem_listExts.1 hl
  rw [← List.toFinset_card_of_nodup hn, ← card_univ]
  congr 1
  ext a
  rw [List.mem_toFinset, hm]

/-- A list of all the elements without repetition, read as a bijection onto `Fin |β|`. -/
noncomputable def listEquiv (l : {l // l ∈ listExts (univ : Finset β)}) : Fin (Fintype.card β) ≃ β :=
  Equiv.ofBijective (fun k => l.1[k.1]'(by rw [length_of_mem_listExts_univ l.2]; exact k.2))
    ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff (mem_listExts.1 l.2).1).1 h),
      fun w => by
        obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (((mem_listExts.1 l.2).2.1 w).2 (mem_univ w))
        exact ⟨⟨i, by rw [← length_of_mem_listExts_univ l.2]; exact hi⟩, h⟩⟩

/-- Linear extensions are the lists of all the elements in which no element follows one
above it. -/
noncomputable def linExtEquiv : LinExt β ≃ {l // l ∈ listExts (univ : Finset β)} where
  toFun L := ⟨L.toList, L.toList_mem⟩
  invFun l := ⟨(listEquiv l).symm, fun a b hab => by
    by_contra hle
    have hlt : (listEquiv l).symm b < (listEquiv l).symm a := by
      refine lt_of_le_of_ne (not_lt.1 hle) fun h => ?_
      exact hab.ne ((listEquiv l).symm.injective h).symm
    have hp := List.pairwise_iff_getElem.1 (mem_listExts.1 l.2).2.2 _ _
      (by rw [length_of_mem_listExts_univ l.2]; exact ((listEquiv l).symm b).2)
      (by rw [length_of_mem_listExts_univ l.2]; exact ((listEquiv l).symm a).2) hlt
    have ha : l.1[((listEquiv l).symm a : ℕ)]'(by
        rw [length_of_mem_listExts_univ l.2]; exact ((listEquiv l).symm a).2) = a :=
      (listEquiv l).apply_symm_apply a
    have hb : l.1[((listEquiv l).symm b : ℕ)]'(by
        rw [length_of_mem_listExts_univ l.2]; exact ((listEquiv l).symm b).2) = b :=
      (listEquiv l).apply_symm_apply b
    rw [ha, hb] at hp
    exact hp hab⟩
  left_inv L := by
    refine Subtype.ext (Equiv.ext fun w => ?_)
    show (listEquiv ⟨L.toList, L.toList_mem⟩).symm w = L.1 w
    rw [Equiv.symm_apply_eq]
    show w = L.toList[((L.1 w : Fin _) : ℕ)]'_
    rw [LinExt.getElem_toList]
    exact (L.1.symm_apply_apply w).symm
  right_inv l := by
    refine Subtype.ext (List.ext_getElem ?_ fun k h₁ _ => ?_)
    · exact (LinExt.length_toList _).trans (length_of_mem_listExts_univ l.2).symm
    · exact (LinExt.getElem_toList _ h₁).trans rfl

/-- Counting linear extensions as lists. -/
theorem natCard_linExt_eq (E : List β → Prop) [DecidablePred E] :
    Nat.card {L : LinExt β // E L.toList} = #{l ∈ listExts (univ : Finset β) | E l} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ((linExtEquiv.subtypeEquiv fun L => Iff.rfl).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ listExts (univ : Finset β)) E).trans
      (Equiv.subtypeEquivRight fun l => ?_)))
  rw [mem_filter]

omit [DecidableEq β] [DecidableLT β] in
/-- `x` is `k + 1` places before position `n` in `L` iff it is in position `k` from the end
of the first `n` elements. -/
theorem LinExt.reverse_take_getElem? (L : LinExt β) {n : ℕ} (hn : n ≤ Fintype.card β)
    (k : ℕ) (x : β) :
    (L.toList.take n).reverse[k]? = some x ↔ (L.1 x : ℕ) + k + 1 = n := by
  by_cases hk : k < n
  · rw [List.getElem?_reverse (by rw [List.length_take, LinExt.length_toList]; omega),
      List.length_take, LinExt.length_toList, min_eq_left hn, List.getElem?_take,
      ite_eq_left (by omega), LinExt.getElem?_toList_eq_some]
    omega
  · rw [List.getElem?_eq_none (by rw [List.length_reverse, List.length_take]; omega)]
    simp only [reduceCtorEq, false_iff]
    omega

omit [DecidableEq β] [DecidableLT β] in
theorem LinExt.drop_getElem? (L : LinExt β) (n k : ℕ) (z : β) :
    (L.toList.drop n)[k]? = some z ↔ (L.1 z : ℕ) = n + k := by
  rw [List.getElem?_drop, LinExt.getElem?_toList_eq_some]

end PosetSharedMiddle
