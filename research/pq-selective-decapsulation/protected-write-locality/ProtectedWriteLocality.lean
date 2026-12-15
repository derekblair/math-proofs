import Mathlib.Data.Fintype.Card

set_option linter.unnecessarySimpa false

namespace ProtectedWriteLocality

abbrev Bits (I : Type*) := I → Bool

def flip {I : Type*} [DecidableEq I] (v : Bits I) (i : I) : Bits I :=
  fun j => if j=i then !v j else v j

theorem not_self (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem flip_ne {I : Type*} [DecidableEq I] (v : Bits I) (i : I) :
    flip v i ≠ v := by
  intro h
  have hh := congrFun h i
  exact not_self (v i) (by simpa [flip] using hh)

theorem flip_axes {I : Type*} [DecidableEq I] (v : Bits I) {i j : I}
    (h : flip v i=flip v j) : i=j := by
  by_contra hij
  have hh := congrFun h i
  exact not_self (v i) (by simpa [flip,hij] using hh)

theorem flip_flip {I : Type*} [DecidableEq I] (v : Bits I) (i : I) :
    flip (flip v i) i = v := by
  funext j
  by_cases h : j=i <;> simp [flip,h]

theorem flip_commute {I : Type*} [DecidableEq I] (v : Bits I) (i j : I) :
    flip (flip v i) j = flip (flip v j) i := by
  by_cases h : i=j
  · subst j
    rfl
  · funext k
    by_cases a : k=i
    · subst k
      simp [flip,h]
    · by_cases b : k=j
      · subst k
        simp [flip,Ne.symm h]
      · simp [flip,a,b]

/-- In any noncollapsed cube square, the two opposite edges carry
the same physical flip coordinate. -/
theorem square_rigid {I : Type*} [DecidableEq I] (v : Bits I) (a b c d : I)
    (hab : a≠b) (h : flip (flip v a) c = flip (flip v b) d)
    (hn : flip (flip v a) c ≠ v) :
    c=b ∧ d=a := by
  have hca : c≠a := by
    intro hc
    subst c
    exact hn (flip_flip v a)
  have hda : d=a := by
    by_contra hd
    have he := congrFun h a
    exact not_self (v a) (by simpa [flip,Ne.symm hca,hab,Ne.symm hd] using he)
  have hcb : c=b := by
    by_contra hc
    have he := congrFun h b
    have hh : v b = !v b := by
      simpa [flip,Ne.symm hab,Ne.symm hc,hda] using he
    exact not_self (v b) hh.symm
  exact ⟨hcb,hda⟩

/-- Pointwise rigidity for any injective one-bit cube map: the axis
assigned to action i is unchanged by flipping any source coordinate j. -/
theorem physical_axis_unchanged {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : Bits I → Bits J) (hf : Function.Injective f) (axis : Bits I → I → J)
    (h : ∀ v i, f (flip v i) = flip (f v) (axis v i))
    (v : Bits I) (i j : I) :
    axis (flip v j) i = axis v i := by
  by_cases e : i=j
  · subst j
    apply flip_axes (f (flip v i))
    exact (h (flip v i) i).symm.trans (by
      rw [flip_flip, h, flip_flip])
  · have hd : axis v i ≠ axis v j := by
      intro t
      apply e
      apply flip_axes v
      apply hf
      rw [h,h,t]
    have hcycle :
        flip (flip (f v) (axis v i)) (axis (flip v i) j) =
          flip (flip (f v) (axis v j)) (axis (flip v j) i) := by
      rw [← h v i,← h v j,← h (flip v i) j,← h (flip v j) i,flip_commute]
    have hn : flip (flip (f v) (axis v i)) (axis (flip v i) j) ≠ f v := by
      rw [← h v i,← h (flip v i) j]
      intro he
      have hw : flip (flip v i) j = v := hf he
      exact not_self (v i) (by simpa [flip,e] using congrFun hw i)
    exact (square_rigid _ _ _ _ _ hd hcycle hn).2

/-- A canonical code cannot give n different semantic neighbors
one-bit representations around one width-w code unless n ≤ w. -/
theorem one_bit_degree_bound {S : Type*} (n w : Nat)
    (enc : S → Bits (Fin w)) (he : Function.Injective enc)
    (s : S) (neighbors : Fin n → S) (hs : Function.Injective neighbors)
    (hh : ∀ i, ∃ j, enc (neighbors i) = flip (enc s) j) :
    n≤w := by
  classical
  let dir : Fin n → Fin w := fun i => Classical.choose (hh i)
  have hj : ∀ i, enc (neighbors i) = flip (enc s) (dir i) :=
    fun i => Classical.choose_spec (hh i)
  have hd : Function.Injective dir := by
    intro i j h
    exact hs (he ((hj i).trans (h ▸ (hj j).symm)))
  simpa using Fintype.card_le_of_injective dir hd

def toggle {I : Type*} [DecidableEq I] (v : Bits I) (A : Finset I) : Bits I :=
  fun j => if j∈A then !v j else v j

def InFace {I : Type*} [DecidableEq I] (v : Bits I) (A : Finset I) (x : Bits I) : Prop :=
  ∀ j, j∉A → x j=v j

/-- Two adjacent faces around a common corner cannot use a common
free coordinate if they have only that corner in common. -/
theorem unique_corner_disjoint {I : Type*} [DecidableEq I]
    (v : Bits I) (A B : Finset I)
    (h : ∀ x, InFace v A x → InFace v B x → x=v) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  apply flip_ne v i
  apply h
  · intro j hj
    have hji : j≠i := by
      intro x
      subst j
      exact hj hiA
    simp [flip,hji]
  · intro j hj
    have hji : j≠i := by
      intro x
      subst j
      exact hj hiB
    simp [flip,hji]

theorem banks_complementary {d b : Nat} (hd : d=b+b)
    (A B : Finset (Fin d)) (hA : A.card=b) (hB : B.card=b) (h : Disjoint A B) :
    ∀ i, i∈B ↔ i∉A := by
  intro i
  have hu : A∪B = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint h,hA,hB,Finset.card_univ,Fintype.card_fin,hd])
  constructor
  · intro hb ha
    exact Finset.disjoint_left.mp h ha hb
  · intro ha
    have hh : i∈A∪B := by rw [hu]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hh).resolve_left ha

/-- Four consecutive full antipodal traversals in width 2b return
to the original corner when adjacent width-b banks meet only there. -/
theorem four_banks_return {d b : Nat} (hd : d=b+b) (v : Bits (Fin d))
    (A B C D : Finset (Fin d)) (hA : A.card=b) (hB : B.card=b)
    (hC : C.card=b) (hD : D.card=b)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hCD : Disjoint C D) :
    toggle (toggle (toggle (toggle v A) B) C) D = v := by
  funext i
  have p := banks_complementary hd A B hA hB hAB i
  have q := banks_complementary hd B C hB hC hBC i
  have r := banks_complementary hd C D hC hD hCD i
  by_cases ha : i∈A
  · have hb : i∉B := fun h => p.mp h ha
    have hc : i∈C := q.mpr hb
    have hh : i∉D := fun h => r.mp h hc
    simp [toggle,ha,hb,hc,hh]
  · have hb : i∈B := p.mpr ha
    have hc : i∉C := fun h => q.mp h hb
    have hh : i∈D := r.mpr hc
    simp [toggle,ha,hb,hc,hh]

#print axioms square_rigid
#print axioms physical_axis_unchanged
#print axioms one_bit_degree_bound
#print axioms unique_corner_disjoint
#print axioms four_banks_return
end ProtectedWriteLocality
