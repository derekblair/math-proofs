import MathProofs.TomarPencil.RowOverlap

/-! Count a symbol through three cyclic squares. A double fifth symbol
meets all six available common symbols there, each once. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

def orbit := Q.rows ∪ Q.turn.rows ∪ Q.turn.turn.rows

theorem turn_disjoint : Disjoint Q.rows Q.turn.rows := by
  refine disjoint_left.mpr fun l a b => ?_
  have i := (Q.mem_rows.mp a).2.2.1
  have j : S.marksIn Q.V Q.J l = 1 := (Q.turn.mem_rows.mp b).2.2.1
  have k := (Q.positions (Q.subset_rows a)).1
  omega

theorem orbit_freq (i : x ∈ U ∨ x ∈ S.extra) :
    T.freq Q.orbit x = 3 * T.freq Q.rows x := by
  have add (A B : Finset L) (h : Disjoint A B) :
      T.freq (A ∪ B) x = T.freq A x + T.freq B x := by
    rw [freq,fiber,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)]
    rfl
  have last : Disjoint Q.turn.turn.rows Q.rows := Q.turn.turn.turn_disjoint
  rw [orbit,add _ _ (disjoint_union_left.mpr ⟨last.symm,Q.turn.turn_disjoint⟩),
    add _ _ Q.turn_disjoint,Q.turn.turn_freq i,Q.turn_freq i]
  omega

theorem orbit_sub : Q.orbit ⊆ T.rows :=
  union_subset (union_subset Q.subset_rows Q.turn.subset_rows) Q.turn.turn.subset_rows

theorem orbit_out (k : l ∈ Q.orbit) (a : x ∈ U) (b : x ∈ T.symbols l) : x ∈ U \ Q.I := by
  have eq (Z : Finset P) (j : Z ∈ D) (z : x ∈ U \ Z) : x ∈ U \ Q.I := by
    refine mem_sdiff.mpr ⟨a,fun e => (mem_sdiff.mp z).2 ?_⟩
    have g : x ∈ U ∩ Q.I := mem_inter.mpr ⟨a,e⟩
    rw [Q.shared j] at g
    exact (mem_inter.mp g).2
  rcases mem_union.mp k with h|h
  · rcases mem_union.mp h with h|h
    · exact Q.common_out h a b
    exact eq _ Q.j (Q.turn.common_out h a b)
  exact eq _ Q.h (Q.turn.turn.common_out h a b)

theorem orbit_lower (h : ∀ R : S.Selection U D o, R.Matching)
    (k : l ∈ Q.orbit) (a : x ∈ U) (b : x ∈ T.symbols l) (c : y ∈ S.extra)
    (d : y ∈ T.symbols l) : 3 ≤ T.freq Q.rows x + T.freq Q.rows y := by
  rcases mem_union.mp k with t|t
  · rcases mem_union.mp t with t|t
    · exact Q.lower (h _) t a b c d
    rw [← Q.turn_freq (.inl a),← Q.turn_freq (.inr c)]
    exact Q.turn.lower (h _) t a b c d
  rw [← Q.turn_freq (.inl a),← Q.turn_freq (.inr c),← Q.turn.turn_freq (.inl a),
    ← Q.turn.turn_freq (.inr c)]
  exact Q.turn.turn.lower (h _) t a b c d

omit [DecidableEq P] [DecidableEq L] in
theorem saturated {B : Finset P} {f : P → ℕ} (le : ∀ x ∈ B, f x ≤ 1)
    (e : ∑ x ∈ B, f x = B.card) (a : x ∈ B) : f x = 1 := by
  by_contra n
  have t := sum_lt_sum le ⟨x,a,lt_of_le_of_ne (le _ a) n⟩
  simp [e] at t

theorem double_hits (a : x ∈ U \ Q.I) (c : y ∈ S.extra) (two : T.freq Q.rows y = 2) :
    ∃ l ∈ Q.orbit, x ∈ T.symbols l ∧ y ∈ T.symbols l := by
  let B := T.fiber Q.orbit y
  have sub : B ⊆ T.fiber T.rows y := filter_subset_filter _ Q.orbit_sub
  obtain ⟨ne,u⟩ := mem_erase.mp Q.quad.u
  have le (z) (i : z ∈ U \ Q.I) : T.freq B z ≤ 1 :=
    freq_le_one sub S.column u ne.symm c (mem_sdiff.mp i).1
  have eq : ∑ z ∈ U \ Q.I, T.freq B z = (U \ Q.I).card := by
    have sub' : B ⊆ T.rows := (filter_subset _ _).trans Q.orbit_sub
    rw [freq_sum sub' u sdiff_subset (fun _ k _ i =>
      Q.orbit_out (mem_filter.mp k).1 (mem_inter.mp i).2 (mem_inter.mp i).1),Q.common_size]
    change T.freq Q.orbit y = 6
    rw [Q.orbit_freq (.inr c),two]
  obtain ⟨l,j⟩ := card_pos.mp (show 0 < (T.fiber B x).card from
    Nat.lt_of_lt_of_eq (by decide : 0 < 1) (saturated le eq a).symm)
  obtain ⟨b,d⟩ := mem_filter.mp j
  exact ⟨l,(mem_filter.mp b).1,d,(mem_filter.mp b).2⟩

def doubles := S.extra.filter fun y => T.freq Q.rows y = 2

theorem doubles_card (h : ∀ R : S.Selection U D o, R.Matching)
    (a : x ∈ U \ Q.I) (one : T.freq Q.rows x = 1) : Q.doubles.card = 3 := by
  obtain ⟨ne,u⟩ := mem_erase.mp Q.quad.u
  let B := T.fiber Q.orbit x
  have sub : B ⊆ T.fiber T.rows x := filter_subset_filter _ Q.orbit_sub
  have eq (y) (i : y ∈ S.extra) : T.freq B y = if T.freq Q.rows y = 2 then 1 else 0 := by
    have le := freq_le_one sub u S.column ne (mem_sdiff.mp a).1 i
    split
    · rename_i two
      obtain ⟨l,k,b,d⟩ := Q.double_hits a i two
      exact le_antisymm le (card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨k,b⟩,d⟩⟩)
    rename_i no
    by_contra n
    obtain ⟨l,k⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨j,d⟩ := mem_filter.mp k
    obtain ⟨t,b⟩ := mem_filter.mp j
    have e := Q.orbit_lower h t (mem_sdiff.mp a).1 b i d
    have g := Q.extra_freq i
    omega
  have sub' : B ⊆ T.rows := (filter_subset _ _).trans Q.orbit_sub
  rw [doubles,card_filter,← sum_congr rfl eq,
    freq_sum sub' S.column (Subset.refl _) (fun _ _ => inter_subset_right)]
  change T.freq Q.orbit x = 3
  rw [Q.orbit_freq (.inl (mem_sdiff.mp a).1),one]

end TomarPencil.TD.Skeleton.Selection
