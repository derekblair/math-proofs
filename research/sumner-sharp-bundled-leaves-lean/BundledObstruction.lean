
import BundledSatellites
import Mathlib.Data.ZMod.Basic

namespace HubEmbedding

abbrev OddCycle (k : ℕ) := ZMod (2*k+1)

def cyclicArc (k : ℕ) (x y : OddCycle k) : Prop :=
  0 < (y-x).val ∧ (y-x).val ≤ k

instance cyclicDecidable (k : ℕ) : DecidableRel (cyclicArc k) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem cyclicTournament (k : ℕ) : IsTournament (cyclicArc k) := by
  constructor
  · intro v
    simp [cyclicArc]
  · intro x y hxy
    have hn : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
    let _ : NeZero (y-x) := ⟨hn⟩
    have hn₀ : 0 < (y-x).val := by
      have h := (ZMod.val_eq_zero (y-x)).not.mpr hn
      omega
    have hn₁ := ZMod.val_lt (y-x)
    have ee : (x-y).val = 2*k+1-(y-x).val := by
      rw [← neg_sub, ZMod.val_neg_of_ne_zero]
    unfold cyclicArc
    omega

theorem cyclic_in_capacity (k : ℕ) (p : OddCycle k) :
    inScore (cyclicArc k) Finset.univ p ≤ k := by
  let I := Finset.univ.filter fun v => cyclicArc k v p
  let f (u : I) : Fin k := ⟨(p-u.1).val-1, by
    have hh := (Finset.mem_filter.mp u.2).2
    change 0 < (p-u.1).val ∧ (p-u.1).val ≤ k at hh
    omega⟩
  have hI : Function.Injective f := by
    intro u v h
    have h₁ := (Finset.mem_filter.mp u.2).2
    have h₂ := (Finset.mem_filter.mp v.2).2
    change 0 < (p-u.1).val ∧ (p-u.1).val ≤ k at h₁
    change 0 < (p-v.1).val ∧ (p-v.1).val ≤ k at h₂
    have hh : (p-u.1).val-1 = (p-v.1).val-1 := congrArg Fin.val h
    have hh' : (p-u.1).val = (p-v.1).val := by omega
    exact Subtype.ext (sub_right_inj.mp (ZMod.val_injective _ hh'))
  have h := Fintype.card_le_of_injective f hI
  rwa [Fintype.card_coe,Fintype.card_fin] at h

theorem cyclic_out_capacity (k : ℕ) (p : OddCycle k) :
    inScore (fun x y => cyclicArc k y x) Finset.univ p ≤ k := by
  let I := Finset.univ.filter fun v => cyclicArc k p v
  let f (u : I) : Fin k := ⟨(u.1-p).val-1, by
    have hh := (Finset.mem_filter.mp u.2).2
    change 0 < (u.1-p).val ∧ (u.1-p).val ≤ k at hh
    omega⟩
  have hI : Function.Injective f := by
    intro u v h
    have h₁ := (Finset.mem_filter.mp u.2).2
    have h₂ := (Finset.mem_filter.mp v.2).2
    change 0 < (u.1-p).val ∧ (u.1-p).val ≤ k at h₁
    change 0 < (v.1-p).val ∧ (v.1-p).val ≤ k at h₂
    have hh : (u.1-p).val-1 = (v.1-p).val-1 := congrArg Fin.val h
    have hh' : (u.1-p).val = (v.1-p).val := by omega
    exact Subtype.ext (sub_left_inj.mp (ZMod.val_injective _ hh'))
  have h := Fintype.card_le_of_injective f hI
  rwa [Fintype.card_coe,Fintype.card_fin] at h

abbrev ObstructionHost (d r : ℕ) := OddCycle (d-1) ⊕ OddCycle (r-1)

def obstructionArc (d r : ℕ) : ObstructionHost d r → ObstructionHost d r → Prop
  | .inl x, .inl y => cyclicArc (d-1) x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr x, .inr y => cyclicArc (r-1) x y

theorem obstructionTournament (d r : ℕ) : IsTournament (obstructionArc d r) := by
  constructor
  · rintro (x|y)
    · exact (cyclicTournament _).loopless x
    · exact (cyclicTournament _).loopless y
  · rintro (x|y) (x'|y') h
    · exact (cyclicTournament _).orient (fun e => h (congrArg Sum.inl e))
    · simp [obstructionArc]
    · simp [obstructionArc]
    · exact (cyclicTournament _).orient (fun e => h (congrArg Sum.inr e))

theorem obstructionCard {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    Fintype.card (ObstructionHost d r) = 2*d+2*r-2 := by
  simp only [ObstructionHost, Fintype.card_sum, OddCycle, ZMod.card]
  omega

theorem bundled_obstruction {ι : Type*} [Fintype ι] (m : ι → ℕ) {d : ℕ}
    (hd : 0 < d) (hr : 0 < Fintype.card ι) :
    ¬ ∃ f : BundledSatelliteVertex d m ↪ ObstructionHost d (Fintype.card ι),
      ∀ {u v}, BundledSatelliteArc m u v → obstructionArc d (Fintype.card ι) (f u) (f v) := by
  rintro ⟨f,af⟩
  rcases h : f none with p|q
  · let I := Finset.univ.filter fun v => cyclicArc (d-1) v p
    have hp (i : Fin d) : ∃ v : I, Sum.inl v.1 = f (some (.inl i)) := by
      have ha : obstructionArc d (Fintype.card ι) (f (some (.inl i))) (f none) := af trivial
      rw [h] at ha
      rcases hx : f (some (.inl i)) with x|x
      · rw [hx] at ha
        exact ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,rfl⟩
      · rw [hx] at ha
        exact False.elim ha
    choose l hl using hp
    have li : Function.Injective l := by
      intro i j e
      have he := congrArg (fun v : I => (Sum.inl v.1 : ObstructionHost d (Fintype.card ι))) e
      rw [hl,hl] at he
      simpa using f.injective he
    have hle := Fintype.card_le_of_injective l li
    rw [Fintype.card_fin,Fintype.card_coe] at hle
    have hI : I.card ≤ d-1 := cyclic_in_capacity _ p
    omega
  · let O := Finset.univ.filter fun v => cyclicArc (Fintype.card ι-1) q v
    have hp (i : ι) : ∃ v : O, Sum.inr v.1 = f (some (.inr ⟨i,none⟩)) := by
      have ha : obstructionArc d (Fintype.card ι) (f none) (f (some (.inr ⟨i,none⟩))) := af trivial
      rw [h] at ha
      rcases hx : f (some (.inr ⟨i,none⟩)) with x|x
      · rw [hx] at ha
        exact False.elim ha
      · rw [hx] at ha
        exact ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,rfl⟩
    choose l hl using hp
    have li : Function.Injective l := by
      intro i j e
      have he := congrArg (fun v : O => (Sum.inr v.1 : ObstructionHost d (Fintype.card ι))) e
      rw [hl,hl] at he
      have hh := f.injective he
      exact congrArg (fun t : BundleSlot m => t.1) (Sum.inr.inj (Option.some.inj hh))
    have hle := Fintype.card_le_of_injective l li
    rw [Fintype.card_coe] at hle
    have hO : O.card ≤ Fintype.card ι-1 := cyclic_out_capacity _ q
    omega

theorem bundled_satellite_sharp_witness {ι : Type*} [Fintype ι] (m : ι → ℕ) {d s : ℕ}
    (hd : 0 < d) (hr : 0 < Fintype.card ι) (hs : (∑ i, m i) = s) :
    let V := ObstructionHost d (Fintype.card ι)
    let a := obstructionArc d (Fintype.card ι)
    Fintype.card V = 2 * Fintype.card (BundledSatelliteVertex d m) - 2*s - 4 ∧
      IsTournament a ∧
      ¬ ∃ f : BundledSatelliteVertex d m ↪ V,
        ∀ {u v}, BundledSatelliteArc m u v → a (f u) (f v) := by
  dsimp only
  refine ⟨?_, obstructionTournament _ _, bundled_obstruction m hd hr⟩
  rw [obstructionCard hd hr,bundled_satellite_card,hs]
  omega

#print axioms bundled_satellite_sharp_witness
end HubEmbedding

