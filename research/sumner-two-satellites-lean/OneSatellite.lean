import MixedStar

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem score_saturation (ha : IsTournament a) (s : Finset V) (k : ℕ)
    (hc : s.card = 2*k+1) (hb : ∀ v ∈ s, inScore a s v ≤ k) :
    ∀ v ∈ s, inScore a s v = k := by
  apply (Finset.sum_eq_sum_iff_of_le hb).mp
  have he : 2 * (∑ v ∈ s, inScore a s v) = 2 * (s.card*k) := by
    rw [twice_scoreSum a ha s]
    have hh : s.card - 1 = 2*k := by omega
    rw [hh]
    ring
  simpa using Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

theorem satellite_seats [Fintype V] (ha : IsTournament a) {d k : ℕ}
    (hd : 0 < d) (hm : 2 * (d+k+1) ≤ Fintype.card V) :
    ∃ (p q x : V) (A R : Finset V), d ≤ A.card ∧ k ≤ R.card ∧
      a p q ∧ a x q ∧ x ≠ p ∧ x ∉ A ∧ x ∉ R ∧ q ∉ R ∧
      (∀ v ∈ A, a v p) ∧ (∀ v ∈ R, a p v) := by
  classical
  let P (v : V) := d ≤ inScore a Finset.univ v
  let H := Finset.univ.filter fun v => ¬ P v
  let L := Finset.univ.filter P
  let B (p : V) := L.filter (fun v => a p v)
  have hHb (v : V) (hv : v ∈ H) : inScore a H v ≤ d-1 := by
    have hg : ¬ d ≤ inScore a Finset.univ v := (Finset.mem_filter.mp hv).2
    have hi := inScore_mono a (Finset.subset_univ H) v
    omega
  have hH := card_le_of_scores_le a ha H (d-1) hHb
  have hSum : L.card + H.card = Fintype.card V := by
    simpa only [L, H, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P)
  have hL : 2*k+3 ≤ L.card := by omega
  by_cases h : ∃ p ∈ L, k+2 ≤ (B p).card
  · obtain ⟨p, hp, hBp⟩ := h
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (B p).card by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < ((B p).erase u).card by
      rw [Finset.card_erase_of_mem hu]; omega)
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨x, q, hx, hq, hxq⟩ :
        ∃ x q, x ∈ B p ∧ q ∈ B p ∧ a x q := by
      by_cases hh : a v u
      · exact ⟨v, u, hv, hu, hh⟩
      · exact ⟨u, v, hu, hv, (ha.orient hne.symm).mpr hh⟩
    have hn : x ≠ q := by
      intro e
      exact ha.loopless q (e ▸ hxq)
    have hpq := (Finset.mem_filter.mp hq).2
    have hpx := (Finset.mem_filter.mp hx).2
    let A := Finset.univ.filter (fun v => a v p)
    let R := ((B p).erase q).erase x
    refine ⟨p, q, x, A, R, (Finset.mem_filter.mp hp).2, ?_, hpq, hxq, ?_, ?_,
      Finset.notMem_erase _ _, ?_, ?_, ?_⟩
    · have hh := Finset.mem_erase.mpr ⟨hn,hx⟩
      dsimp [R]
      rw [Finset.card_erase_of_mem hh, Finset.card_erase_of_mem hq]
      omega
    · intro e
      exact ha.loopless p (e ▸ hpx)
    · intro hh
      exact IsTournament.noReverse a ha hpx (Finset.mem_filter.mp hh).2
    · intro hh
      exact Finset.notMem_erase q (B p) (Finset.mem_erase.mp hh).2
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
  · push Not at h
    have hLb : L.card ≤ 2*(k+1)+1 := by
      apply card_le_of_scores_le (fun v w => a w v) (ha.reverse a)
      intro v hv
      have hh := h v hv
      change (B v).card ≤ k+1
      omega
    have hcH : H.card = 2*(d-1)+1 := by omega
    have hcL : L.card = 2*(k+1)+1 := by omega
    have hh := score_saturation a ha H (d-1) hcH hHb
    have hl := score_saturation (fun v w => a w v) (ha.reverse a) L (k+1) hcL (by
      intro v hv
      have hh := h v hv
      change (B v).card ≤ k+1
      omega)
    have hCross (u v : V) (hu : u ∈ H) (hv : v ∈ L) : a u v := by
      have hu' : ¬ P u := (Finset.mem_filter.mp hu).2
      have hv' : P v := (Finset.mem_filter.mp hv).2
      have hn : u ≠ v := fun e => hu' (e.symm ▸ hv')
      apply (ha.orient hn).mpr
      intro harc
      have heq : H.filter (fun z => a z u) = Finset.univ.filter (fun z => a z u) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · change inScore a Finset.univ u ≤ inScore a H u
          change ¬ d ≤ inScore a Finset.univ u at hu'
          have hu'' := hh u hu
          omega
      have hb : v ∈ Finset.univ.filter (fun z => a z u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, harc⟩
      rw [← heq] at hb
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2) hv'
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    have huB : (B u).card = k+1 := hl u hu
    obtain ⟨p, hp'⟩ := Finset.card_pos.mp (show 0 < (B u).card by omega)
    obtain ⟨hp, hup⟩ := Finset.mem_filter.mp hp'
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    have hpB : (B p).card = k+1 := hl p hp
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (B p).card by omega)
    have hqL := (Finset.mem_filter.mp hq).1
    have hxL : x ∉ L := by
      intro hx'
      exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
    have hA : ∃ A : Finset V, d ≤ A.card ∧ x ∉ A ∧ (∀ v ∈ A, a v p) := by
      by_cases hd' : d = 1
      · refine ⟨{u}, by simp [hd'], ?_, ?_⟩
        · exact fun e => hxL ((Finset.mem_singleton.mp e).symm ▸ hu)
        · intro v hv
          simpa only [Finset.mem_singleton.mp hv] using hup
      · refine ⟨H.erase x, ?_, Finset.notMem_erase _ _, ?_⟩
        · rw [Finset.card_erase_of_mem hx]; omega
        · intro v hv
          exact hCross v p (Finset.mem_erase.mp hv).2 hp
    obtain ⟨A, hAc, hxA, hAp⟩ := hA
    refine ⟨p, q, x, A, (B p).erase q, hAc, ?_,
      (Finset.mem_filter.mp hq).2, hCross x q hx hqL, ?_, hxA, ?_,
      Finset.notMem_erase _ _, hAp, ?_⟩
    · rw [Finset.card_erase_of_mem hq]; omega
    · intro e
      exact hxL (e.symm ▸ hp)
    · intro hh
      exact hxL (Finset.mem_filter.mp (Finset.mem_erase.mp hh).2).1
    · intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

/-- Hub = outer none; designated child = right/some/none; satellite = right/none. -/
abbrev SatelliteVertex (d k : ℕ) := Option (Fin d ⊕ Option (Option (Fin k)))

def SatelliteArc {d k : ℕ} : SatelliteVertex d k → SatelliteVertex d k → Prop
  | some (.inl _), none => True
  | none, some (.inr (some _)) => True
  | some (.inr none), some (.inr (some none)) => True
  | _, _ => False

/-- The hub has d inward leaves, and r=k+1 outward children. The designated
child also receives an arc from the satellite. Only d≥1 is required. -/
theorem one_satellite_two_n_sub_four [Fintype V] (ha : IsTournament a) {d k : ℕ}
    (hd : 0 < d)
    (hm : 2 * Fintype.card (SatelliteVertex d k) - 4 ≤ Fintype.card V) :
    ∃ f : SatelliteVertex d k ↪ V, ∀ {u v}, SatelliteArc u v → a (f u) (f v) := by
  simp only [SatelliteVertex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hm
  have hm' : 2 * (d+k+1) ≤ Fintype.card V := by omega
  obtain ⟨p,q,x,A,R,hA,hR,hpq,hxq,hxp,hxA,hxR,hqR,hAp,hpR⟩ := satellite_seats a ha hd hm'
  obtain ⟨fA⟩ : Nonempty (Fin d ↪ A) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hA
  obtain ⟨fR⟩ : Nonempty (Fin k ↪ R) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hR
  let f : SatelliteVertex d k → V
    | none => p
    | some (.inl i) => (fA i).1
    | some (.inr none) => x
    | some (.inr (some none)) => q
    | some (.inr (some (some j))) => (fR j).1
  have hAi (i : Fin d) : a (fA i).1 p := hAp _ (fA i).2
  have hRj (j : Fin k) : a p (fR j).1 := hpR _ (fR j).2
  have nAp (i : Fin d) : (fA i).1 ≠ p :=
    fun e => ha.loopless p (e ▸ hAi i)
  have nRp (j : Fin k) : (fR j).1 ≠ p :=
    fun e => ha.loopless p (e ▸ hRj j)
  have nAx (i : Fin d) : (fA i).1 ≠ x :=
    fun e => hxA (e ▸ (fA i).2)
  have nRx (j : Fin k) : (fR j).1 ≠ x :=
    fun e => hxR (e ▸ (fR j).2)
  have nRq (j : Fin k) : (fR j).1 ≠ q :=
    fun e => hqR (e ▸ (fR j).2)
  have nqp : q ≠ p := fun e => ha.loopless p (e ▸ hpq)
  have nxq : x ≠ q := fun e => ha.loopless q (e ▸ hxq)
  have nAq (i : Fin d) : (fA i).1 ≠ q :=
    fun e => IsTournament.noReverse a ha hpq (e ▸ hAi i)
  have nAR (i : Fin d) (j : Fin k) : (fA i).1 ≠ (fR j).1 :=
    fun e => IsTournament.noReverse a ha (hRj j) (e ▸ hAi i)
  have hAf (i i' : Fin d) (e : (fA i).1 = (fA i').1) : i = i' :=
    fA.injective (Subtype.ext e)
  have hRf (i i' : Fin k) (e : (fR i).1 = (fR i').1) : i = i' :=
    fR.injective (Subtype.ext e)
  have hf : Function.Injective f := by
    intro u v huv
    rcases u with _ | (i | (_ | (_ | j))) <;>
      rcases v with _ | (i' | (_ | (_ | j'))) <;>
      simp only [f] at huv
    · rfl
    · exact False.elim (nAp i' huv.symm)
    · exact False.elim (hxp huv.symm)
    · exact False.elim (nqp huv.symm)
    · exact False.elim (nRp j' huv.symm)
    · exact False.elim (nAp i huv)
    · exact congrArg (fun t => some (Sum.inl t)) (hAf i i' huv)
    · exact False.elim (nAx i huv)
    · exact False.elim (nAq i huv)
    · exact False.elim (nAR i j' huv)
    · exact False.elim (hxp huv)
    · exact False.elim (nAx i' huv.symm)
    · rfl
    · exact False.elim (nxq huv)
    · exact False.elim (nRx j' huv.symm)
    · exact False.elim (nqp huv)
    · exact False.elim (nAq i' huv.symm)
    · exact False.elim (nxq huv.symm)
    · rfl
    · exact False.elim (nRq j' huv.symm)
    · exact False.elim (nRp j huv)
    · exact False.elim (nAR i' j huv.symm)
    · exact False.elim (nRx j huv)
    · exact False.elim (nRq j huv)
    · exact congrArg (fun t => some (Sum.inr (some (some t)))) (hRf j j' huv)
  refine ⟨⟨f,hf⟩,?_⟩
  intro u v huv
  rcases u with _ | (_ | (_ | (_ | _))) <;>
    rcases v with _ | (_ | (_ | (_ | _))) <;>
    simp only [SatelliteArc] at huv <;> first | contradiction | exact hpq | exact hxq | exact hAi _ | exact hRj _

#print axioms one_satellite_two_n_sub_four
end HubEmbedding


