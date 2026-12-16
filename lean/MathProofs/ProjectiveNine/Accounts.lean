import MathProofs.ProjectiveNine.Counting

namespace ProjectiveNine
open Finset

variable {F V : Type} [DecidableEq F] [DecidableEq V] {M : Frame F V}
  {U : Finset V} {s : Survey F V}

theorem fits.triangle {i d u : ℕ} (t : fits i d u) : i = 0 ↔ d = 3 := by
  obtain ⟨_,a,b,_⟩ := t
  by_cases h : i < 16
  · rw [(a h).1]
    unfold deg
    split_ifs <;> omega
  · have := b (by omega)
    omega

theorem Labelled.spec (p : Labelled M U s) (v : V) (i : ℕ) :
    (s.site v).special i = (shade (M.special U) v : ℤ) * (s.site v).times i := by
  obtain ⟨f,g,h,d,e,t,z,a⟩ := p.sorted v
  obtain ⟨l,r,_⟩ := p.legal v
  rw [a] at l r
  change s.face f ≤ s.face g at l
  change s.face g ≤ s.face h at r
  have q : v ∈ M.special U ↔ v ∈ U ∧ s.face f = 0 := by
    simp [Frame.special,z,← (p.fitsFace _).triangle]
    omega
  simp only [Corner.special,a,shade,q]
  split_ifs <;> simp_all

theorem sum_shade (W T : Finset V) : (∑ v ∈ T, (shade W v : ℤ)) = countU W T := by
  simp only [shade, Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_boole,countU,filter_mem_eq_inter]

namespace Labelled
variable [Fintype F] [Fintype V]

theorem equation (p : Labelled M U s) (i : ℕ) (g : V → ℤ) (a : ℤ)
    (h : ∀ f, s.face f = i → ∑ v ∈ M.rim f, g v = a) :
    (∑ f, -a * bit i (s.face f)) + (∑ v, g v * (s.site v).times i) = 0 := by
  rw [p.count,← sum_add_distrib]
  apply sum_eq_zero
  intro f _
  by_cases t : s.face f = i
  · rw [h f t]; ring
  · simp [bit,t]

theorem inequality (p : Labelled M U s) (i : ℕ) (g : V → ℤ) (a : ℤ)
    (h : ∀ f, s.face f = i → ∑ v ∈ M.rim f, g v ≤ a) :
    (∑ f, -a * bit i (s.face f)) + (∑ v, g v * (s.site v).times i) ≤ 0 := by
  rw [p.count,← sum_add_distrib]
  apply sum_nonpos
  intro f _
  by_cases t : s.face f = i
  · have e := h f t
    simp only [bit,t,ite_true,mul_one]
    omega
  · simp [bit,t]

theorem ledger (p : Labelled M U s) (euler : Fintype.card V + 2 = 2*Fintype.card F)
    (few : U.card ≤ 9) (other : ∃ f, s.face f ≠ 4)
    (once : ∀ f, s.face f ∈ [7,11,14,15,17] → countU (M.special U) (M.rim f) ≤ 1) :
    Sound s := by
  refine ⟨fun f => (p.fitsFace f).1,p.legal,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun i j k hi _ h => p.pair i j k hi h⟩
  · simp [Survey.sum, Rule.row]
    omega
  · intro i hi
    have a := p.equation i (fun _ => 1) (deg i) (by
      intro f h
      subst i
      simp [((p.fitsFace f).2.1 hi).1])
    simpa [Survey.sum,Rule.row] using a
  · intro i hi
    have a := p.equation i (fun v => shade U v) (bare i) (by
      intro f h
      subst i
      rw [sum_shade,((p.fitsFace f).2.1 hi).2])
    simpa [Survey.sum,Rule.row,p.color] using a
  · simp only [Survey.sum,Rule.row,p.color,sum_shade,countU,univ_inter,sum_const_zero,add_zero]
    omega
  · obtain ⟨f,h⟩ := other
    have z : (univ.filter fun i => s.face i = 4) ⊂ univ :=
      ⟨filter_subset _ _,fun a => h (mem_filter.mp (a (mem_univ f))).2⟩
    have n := card_lt_card z
    simp only [Survey.sum,Rule.row,bit,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one,
      mul_zero,add_zero]
    omega
  · intro i hi
    have a := p.inequality i (fun _ => -1) (-9) (by
      intro f h
      have := (p.fitsFace f).2.2.1 (by omega)
      simp
      omega)
    simpa [Survey.sum,Rule.row] using a
  · have a := p.inequality 16 (fun v => (shade U v : ℤ)-2) (-17) (by
      intro f h
      have := (p.fitsFace f).2.2.2.1 h
      rw [sum_sub_distrib,sum_shade,sum_const,nsmul_eq_mul]
      omega)
    simpa [Survey.sum,Rule.row,p.color] using a
  · have a := p.inequality 17 (fun v => -(shade U v : ℤ)) (-6) (by
      intro f h
      have := ((p.fitsFace f).2.2.2.2 h).1
      rw [sum_neg_distrib,sum_shade]
      omega)
    simpa [Survey.sum,Rule.row,p.color] using a
  · intro i hi
    have a := p.inequality i (fun v => shade (M.special U) v) 1 (by
      intro f h
      rw [sum_shade]
      exact_mod_cast once f (h.symm ▸ hi))
    simpa [Survey.sum,Rule.row,p.spec] using a
  · intro i hi h
    have W : (∑ f, bit i (s.face f)) ≤ 0 := by
      simpa [Cut.holds,weight,Survey.sum,hi.ne] using h
    simp only [bit,sum_boole] at W
    have a := p.inequality i (fun _ => 1) 0 (by
      intro f hf
      have : 0 < (univ.filter fun f => s.face f = i).card := card_pos.mpr
        ⟨f,mem_filter.mpr ⟨mem_univ f,hf⟩⟩
      omega)
    simpa [Survey.sum,Rule.row] using a

end Labelled
end ProjectiveNine
