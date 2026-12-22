import MathProofs.TomarPencil.Unresolved

/-! Work solely on the input to the spread search. For each affine column
the blocks through an axis point, excluding the axis itself, cut that
column into three disjoint triples. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable (S : T.Skeleton) {U V Y : Finset P} {a b x : P} {l m : L}

def cols := T.columns.erase S.extra
def axisPts := S.block S.axis
def painted (Y : Finset P) := (S.K \ S.axisPts) ∩ Y
def weight (Y : Finset P) (l : L) := (S.block l ∩ S.painted Y).card

omit [DecidableEq L] in
theorem axis_card : S.axisPts.card = 4 := (S.four _ S.axis_in).1

omit [DecidableEq L] in
theorem cols_card : S.cols.card = 4 := by
  rw [cols,card_erase_of_mem S.column,T.five]

omit [DecidableEq L] in
theorem subset (u : U ∈ S.cols) : U ⊆ S.K \ S.axisPts :=
  (S.affine _ (mem_erase.mp u).2 (mem_erase.mp u).1).1

omit [DecidableEq L] in
theorem diff (u : U ∈ S.cols) (v : V ∈ S.cols) (n : U ≠ V) : Disjoint U V :=
  disjoint_left.mpr fun _ i j => n (T.separate _ (mem_erase.mp u).2 _ (mem_erase.mp v).2 _ i j)

def bundle (U : Finset P) (a : P) :=
  S.lines.filter fun l => l ≠ S.axis ∧ a ∈ S.block l ∧ (S.block l ∩ U).Nonempty

theorem in_bundle (u : U ∈ S.cols) (ha : a ∈ S.axisPts) (hl : l ∈ S.bundle U a) :
    l ∈ S.lines ∧ l ∉ T.rows ∧ S.block l ∩ S.axisPts = {a} ∧
      S.block l \ S.axisPts ⊆ U ∧ (S.block l ∩ U).card = 3 := by
  obtain ⟨k,n,h,⟨y,t⟩⟩ := mem_filter.mp hl
  obtain ⟨i,j⟩ := mem_inter.mp t
  have non : l ∉ T.rows := by
    rw [S.trans]
    exact fun r => disjoint_left.mp (mem_filter.mp r).2 h ha
  have s := S.meets k n non
  have r := S.triple k n non (mem_erase.mp u).2 (mem_erase.mp u).1 i j
  refine ⟨k,non,(eq_of_subset_of_card_le ?_ ?_).symm,?_,r⟩
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨h,ha⟩)
  · rw [card_singleton]; exact le_of_eq s
  have sub : S.block l ∩ U ⊆ S.block l \ S.axisPts := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).1,(mem_sdiff.mp
      (S.subset u (mem_inter.mp hz).2)).2⟩
  have w := card_sdiff_add_card_inter (S.block l) (S.block S.axis)
  rw [s,(S.four _ k).1] at w
  rw [← eq_of_subset_of_card_le sub (by rw [r]; unfold axisPts; omega)]
  exact inter_subset_right

theorem meet_in (u : U ∈ S.cols) (ha : a ∈ S.axisPts) (hl : l ∈ S.bundle U a) :
    S.block l ∩ S.painted Y = S.block l ∩ (U ∩ Y) := by
  ext y
  simp only [painted,mem_inter,mem_sdiff]
  exact ⟨fun ⟨i,⟨_,n⟩,j⟩ =>
    ⟨i,(S.in_bundle u ha hl).2.2.2.1 (mem_sdiff.mpr ⟨i,n⟩),j⟩,
    fun ⟨i,k,j⟩ => ⟨i,mem_sdiff.mp (S.subset u k),j⟩⟩

theorem through (u : U ∈ S.cols) (ha : a ∈ S.axisPts) (hx : x ∈ U) :
    ∃! l, l ∈ S.bundle U a ∧ x ∈ S.block l := by
  obtain ⟨k,n⟩ := mem_sdiff.mp (S.subset u hx)
  obtain ⟨l,⟨hl,i,j⟩,unique⟩ := S.join _ k _ ((S.four _ S.axis_in).2 ha)
    (fun e => n (e.symm ▸ ha))
  refine ⟨l,⟨mem_filter.mpr ⟨hl,fun e => n (show x ∈ S.block S.axis by rw [← e]; exact i),j,⟨x,mem_inter.mpr ⟨i,hx⟩⟩⟩,i⟩,?_⟩
  rintro m ⟨hm,t⟩
  exact unique _ ⟨(mem_filter.mp hm).1,t,(mem_filter.mp hm).2.2.1⟩

theorem bundle_card (u : U ∈ S.cols) (ha : a ∈ S.axisPts) : (S.bundle U a).card = 3 := by
  have t := sum_hits _ S.block U 3 (fun _ h => S.through u ha h)
    (fun _ hl => (S.in_bundle u ha hl).2.2.2.2)
  rw [T.nine _ (mem_erase.mp u).2] at t
  omega

theorem bundle_sum (A : T.Subarray S.extra Y) (u : U ∈ S.cols) (ha : a ∈ S.axisPts) :
    ∑ l ∈ S.bundle U a, S.weight Y l = 3 := by
  have f (l) (hl : l ∈ S.bundle U a) :
      S.weight Y l = (S.block l ∩ (U ∩ Y)).card := congrArg Finset.card (S.meet_in u ha hl)
  have g (x) (hx : x ∈ U ∩ Y) : degree (S.bundle U a) S.block x = 1 :=
    unique_card (by simp only [mem_filter]; exact S.through u ha (mem_inter.mp hx).1)
  rw [sum_congr rfl f,← count_reverse,sum_congr rfl g,sum_const,smul_eq_mul,mul_one,
    A.three U (mem_erase.mp u).2 (mem_erase.mp u).1]

theorem bundle_disjoint (u : U ∈ S.cols) (v : V ∈ S.cols) (n : U ≠ V)
    (ha : a ∈ S.axisPts) (hb : b ∈ S.axisPts) (k : a ≠ b)
    (hl : l ∈ S.bundle U a) (hm : m ∈ S.bundle V b) :
    Disjoint (S.block l) (S.block m) := by
  obtain ⟨_,_,s,f,_⟩ := S.in_bundle u ha hl
  obtain ⟨_,_,t,g,_⟩ := S.in_bundle v hb hm
  apply disjoint_left.mpr
  intro x i j
  by_cases h : x ∈ S.axisPts
  · have r : x ∈ ({a} : Finset P) := s ▸ mem_inter.mpr ⟨i,h⟩
    have w : x ∈ ({b} : Finset P) := t ▸ mem_inter.mpr ⟨j,h⟩
    exact k ((mem_singleton.mp r).symm.trans (mem_singleton.mp w))
  exact disjoint_left.mp (S.diff u v n) (f (mem_sdiff.mpr ⟨i,h⟩)) (g (mem_sdiff.mpr ⟨j,h⟩))

end TomarPencil.TD.Skeleton
