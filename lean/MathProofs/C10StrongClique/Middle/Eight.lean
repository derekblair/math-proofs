import MathProofs.C10StrongClique.Middle.Dense
import MathProofs.C10StrongClique.Middle.LargePiece
import MathProofs.C10StrongClique.Cover

/-! Small matchings at caps eight and ten. If the cover argument does
not apply, one piece must be large enough to make up the deficit. Only
a dense nine-vertex piece can do so. -/

namespace C10Profile.Middle
open Finset SimpleGraph

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem cap_on [DecidableEq V] {d : ℕ} (cap : ∀ x, H.degree x ≤ d)
    (S : Finset V) (v : S) : (H.induce (S : Set V)).degree v ≤ d := by
  have z := Barrier.induced_cap (H := H) cap (S : Set V) v
  simp only [← card_neighborFinset_eq_degree,neighborFinset,Set.toFinset_card,
    Fintype.card_eq_nat_card] at z ⊢
  exact z

private theorem meets [DecidableEq V] {d : ℕ} (hd : d ≤ 10) (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ d) (S : Finset V) (n : S.card = 9)
    (dense : 32 ≤ (H.induce (S : Set V)).edgeFinset.card)
    {x y} (xy : H.Adj x y) : x ∈ S ∨ y ∈ S := by
  by_contra! no
  let L := H.induce (S : Set V)
  let N (v : V) := univ.filter fun i : S => G.Adj v i
  have small : (N x ∪ N y).card ≤ 2 := (card_union_le _ _).trans
    (Nat.add_le_add (scarce sub free S n dense x no.1) (scarce sub free S n dense y no.2))
  have cover ⦃a b : S⦄ (ab : L.Adj a b) : a ∈ N x ∪ N y ∨ b ∈ N x ∪ N y := by
    have h := strong xy (show H.Adj a b from ab)
    simp only [N,mem_union,mem_filter,mem_univ,true_and]
    rcases h with h|h|h|h|h|h|h|h
    · exact (no.1 (h.symm ▸ a.property)).elim
    · exact (no.1 (h.symm ▸ b.property)).elim
    · exact (no.2 (h.symm ▸ a.property)).elim
    · exact (no.2 (h.symm ▸ b.property)).elim
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  have bound (v : S) : L.degree v ≤ d :=
    cap_on (H := H) (fun x => (H.degree_le_of_le sub).trans (cap x)) S v
  have t := Barrier.sum_bound (H := L) (N x ∪ N y) (fun _ : Empty => ∅) bound
    (fun _ _ e => (cover e).imp_right Or.inl)
  simp only [Fintype.sum_empty,Nat.add_zero] at t
  change 32 ≤ L.edgeFinset.card at dense
  have le := Nat.mul_le_mul small hd
  omega

private def RangePair (d k g : ℕ) :=
  (d = 8 ∧ k = 5 ∧ g = 0) ∨ (d = 10 ∧ k = 6 ∧ g = 5)

private theorem scalar {d k g e m : ℕ} (range : RangePair d k g)
    (pos : 0 < m/2) (size : m/2 ≤ k) (rich : d * (m/2) ≤ e + g)
    (cl : e ≤ m.choose 2) (ten : m = 10 → e ≤ 37)
    (eleven : m = 11 → e ≤ 40) (sharp : m = 11 → d = 8 → e ≤ 39)
    (twelve : m = 12 → e ≤ 46) (thirteen : m = 13 → e ≤ 53) : m = 9 := by
  have lo : 2 ≤ m := by omega
  have hi : m ≤ 13 := by unfold RangePair at range; omega
  interval_cases m <;> norm_num [Nat.choose] at cl rich <;>
    rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

private theorem piece [DecidableEq V] {d k g : ℕ} (range : RangePair d k g)
    (free : Free H) (cap : ∀ v, H.degree v ≤ d)
    (S : Finset V) (pos : 0 < S.card / 2) (size : S.card / 2 ≤ k)
    (rich : d * (S.card / 2) ≤ (H.induce (S : Set V)).edgeFinset.card + g) : S.card = 9 := by
  let K := H.induce (S : Set V)
  have h := free.pull K (Function.Embedding.subtype _) (fun _ _ e => e)
  have n : Fintype.card (↥(S : Set V)) = S.card := by simp
  have b := K.card_edgeFinset_le_card_choose_two
  rw [n] at b
  apply scalar range pos size rich b
  · exact fun eq => Density.ten h (n.trans eq)
  · exact fun eq => forty h (n.trans eq)
  · rintro eq rfl
    exact eleven (G := K) h (cap_on (H := H) cap S) (n.trans eq)
  · exact fun eq => forty_six h (n.trans eq)
  · exact fun eq => fifty_three h (n.trans eq)

set_option maxHeartbeats 800000 in
theorem via_cover {d k g : ℕ} (range : (d = 8 ∧ k = 5 ∧ g = 0) ∨
    (d = 10 ∧ k = 6 ∧ g = 5)) (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ d) (small : SmallMatching H k)
    (large : d * k ≤ H.edgeFinset.card + g) : Cover H k := by
  classical
  have deg (v : V) : H.degree v ≤ d := (H.degree_le_of_le sub).trans (cap v)
  have safe := free.pull H (Function.Embedding.refl V) (fun _ _ e => sub e)
  obtain ⟨R,I,_,F,budget,dis,pieces⟩ := Barrier.decomposition H small
  let j (i : I) := (F i).card / 2
  let E (i : I) := (H.induce (F i : Set V)).edgeFinset.card
  change R.card + ∑ i, j i ≤ k at budget
  have count : H.edgeFinset.card ≤ R.card * d + ∑ i, E i := Barrier.sum_bound R F deg pieces
  have cl (i) : E i ≤ (F i).card.choose 2 := by
    simpa using (H.induce (F i : Set V)).card_edgeFinset_le_card_choose_two
  have single (i : I) : j i ≤ ∑ t, j t := single_le_sum (f := j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have trivialPiece (i) (h : j i = 0) : E i = 0 := by
    have t := cl i
    rw [Nat.choose_eq_zero_of_lt (show (F i).card < 2 by unfold j at h; omega)] at t
    omega
  by_cases empty : ∀ i, j i = 0
  · have e : ∑ i, E i = 0 := sum_eq_zero fun i _ => trivialPiece _ (empty i)
    have size : R.card = k := by
      rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    refine ⟨R,size,?_⟩
    intro x y h
    rcases pieces h with a|b|⟨i,a,b⟩
    · exact .inl a
    · exact .inr b
    have := empty i
    unfold j at this
    exact (h.ne (card_le_one.mp (show (F i).card ≤ 1 by omega) x a y b)).elim
  push Not at empty
  obtain ⟨i,pos,rich⟩ : ∃ i, 0 < j i ∧ d * j i ≤ E i + g := by
    by_contra! bad
    obtain ⟨w,hw⟩ := empty
    have lt := bad w (by omega)
    have le : ∑ i ∈ univ.erase w, E i ≤ ∑ i ∈ univ.erase w, d * j i := by
      apply sum_le_sum
      intro i _
      by_cases h : j i = 0
      · simp [trivialPiece i h]
      exact (Nat.le_add_right _ g).trans (bad i (by omega)).le
    rw [← mul_sum] at le
    have a := add_sum_erase univ E (mem_univ w)
    have b := add_sum_erase univ j (mem_univ w)
    rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have n := piece (k := k) range safe deg (F i) pos ((single i).trans (by omega)) rich
  have eq : j i = 4 := by simp [j,n]
  let U := univ.erase i
  have rest : R.card + ∑ t ∈ U, j t + 4 ≤ k := by
    have h := add_sum_erase univ j (mem_univ i)
    unfold U; omega
  have tiny (t) (ht : t ∈ U) : j t ≤ ∑ t ∈ U, j t :=
    single_le_sum (f := j) (fun _ _ => Nat.zero_le _) ht
  by_cases r : R.card + 4 = k
  case neg =>
    let b := if k = 5 then 3 else 5
    have le : ∑ t ∈ U, E t ≤ ∑ t ∈ U, b * j t := by
      apply sum_le_sum
      intro t ht
      have h := tiny t ht
      have c := cl t
      have u : (F t).card ≤ 5 := by unfold j at h rest; omega
      unfold b j
      unfold j at h rest
      interval_cases (F t).card <;> norm_num [Nat.choose] at c h ⊢ <;> (try split_ifs) <;> omega
    rw [← mul_sum] at le
    have upper := cl i
    rw [n,show Nat.choose 9 2 = 36 by decide] at upper
    have h := add_sum_erase univ E (mem_univ i)
    unfold U at *
    unfold b at le
    rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at le <;> omega
  have dense : 32 ≤ E i := by
    rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  let T := R ∪ F i
  have size : T.card = k+5 := by unfold T; rw [card_union_of_disjoint (dis i),n]; omega
  let L := H.induce (T : Set V)
  have hit (x y : V) (xy : H.Adj x y) : x ∈ T := by
    have meet := meets (show d ≤ 10 by omega) sub strong free cap _ n dense xy
    rcases pieces xy with a|a|⟨t,a,b⟩
    · exact mem_union_left _ a
    · exact mem_union_right _ (meet.resolve_right (Finset.disjoint_left.mp (dis i) a))
    by_cases h : t = i
    · subst t; exact mem_union_right _ a
    have z := tiny t (mem_erase.mpr ⟨h,mem_univ _⟩)
    unfold j at z rest
    exact (xy.ne (card_le_one.mp (show (F t).card ≤ 1 by omega) x a y b)).elim
  have incl : H.edgeFinset ⊆ L.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have xy := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      exact mem_image.mpr ⟨s((⟨x,hit x y xy⟩ : T),(⟨y,hit y x xy.symm⟩ : T)),mem_edgeFinset.mpr
        (L.mem_edgeSet.mpr xy),rfl⟩
  have e := (card_le_card incl).trans card_image_le
  have no := safe.pull L (Function.Embedding.subtype _) (fun _ _ e => e)
  have sz : Fintype.card (↥(T : Set V)) = k+5 := by simpa using size
  rcases range with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have := Density.ten no sz
    omega
  · have := forty no sz
    omega

theorem eight (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ 8) (small : SmallMatching H 5) : H.edgeFinset.card ≤ 39 := by
  by_contra! large
  exact large.not_ge (Common.five_cover sub strong free cap
    (via_cover (g := 0) (.inl ⟨rfl,rfl,rfl⟩) sub strong free cap small (by omega)))

end C10Profile.Middle
