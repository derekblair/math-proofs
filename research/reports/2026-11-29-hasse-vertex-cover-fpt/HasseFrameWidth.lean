import HasseFrameSamples

/-! Pair width from the core length and label count. -/
namespace HasseCounting.Stack.Reader
open HasseVertexCoverFPT CoMoMParameterDegree

def scale (h : ℕ) := 1 + countFactor h + bitFactor (types (2*h)) (4*h+2)

def pairWidth (h n : ℕ) := 8 * (scale h * (n+1))^3

theorem scale_primitive : Nat.Primrec scale :=
  plus (plus (Nat.Primrec.const 1) countFactor_primitive) bit_factor_primitive

theorem width_primitive : Nat.Primrec (fun k => 8 * (scale (2*k))^3) :=
  HasseCounting.times (Nat.Primrec.const 8)
    (power (scale_primitive.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)) (Nat.Primrec.const 3))

theorem width_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    pairWidth (Exec.core I).length I.n ≤
      8 * (scale (2*k))^3 * (I.n+1)^3 := by
  have hh : (Exec.core I).length ≤ 2*k := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have hs : scale (Exec.core I).length ≤ scale (2*k) := by
    unfold scale countFactor bitFactor entryFactor gridFactor degreeBound types
    gcongr; omega
  rw [pairWidth, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))

theorem width_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    pairWidth (Exec.core I).length I.n ≤
      8 * (scale (2*k))^3 * ((encodeInput I).length+1)^3 := by
  exact (width_labels I hk).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by rw [input_length]; omega) _))

theorem width_output (h n : ℕ) : Points.interpWidth n ≤ pairWidth h n := by
  have e : 1 ≤ scale h := by unfold scale; omega
  have g := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (n+1) e) 3
  unfold Points.interpWidth pairWidth
  nlinarith

theorem width_lag {c g b t : ℕ} (ht : 1 ≤ t) (hc : c ≤ t) (hg : g ≤ t) (hb : b ≤ t^2) :
    Lagrange.lagBits c g b + 2 ≤ 8*t^3 := by
  calc
    _ ≤ t*(1+t^2)+(t+1)*t*t+2 := by unfold Lagrange.lagBits; gcongr
    _ ≤ _ := by nlinarith [Nat.pow_le_pow_right ht (show 2 ≤ 3 by decide)]

theorem magnitudes (I : Input) (j : ℕ) :
    ∃ A G β g : ℕ, (∀ i < (retained I).length,
      |(value I j i).num| ≤ A ∧ (sample I i : ℤ) ≤ G) ∧ |(1 : ℤ)| ≤ A ∧
      1 ≤ G ∧ A ≤ 2^β ∧ G < 2^g ∧
      Lagrange.lagBits (retained I).length g β + 2 ≤ pairWidth (Exec.core I).length I.n := by
  let h := (Exec.core I).length
  let t := scale h * (I.n+1)
  let b := bitBudget (types (2*h)) (4*h+2) I.n
  have hk : hasCoverAtMost I h := by
    refine ⟨selected I, selected_cover I, ?_⟩
    rw [show h = _ from (Exec.core_perm I).length_eq, Finset.length_toList, chosen, Finset.card_map]
  have ht : 1 ≤ t := Nat.mul_pos (by unfold scale; omega) (by omega)
  have hg : Layout.points h (Fintype.card (Vertex I)) ≤ t := by
    rw [vertex_card]
    refine (Nat.le_succ _).trans ((Points.points_two_pow h I.n).trans (Nat.mul_le_mul_right _ ?_))
    have e : Points.pointsExp h ≤ 2^4*(2*h+1)^2 := by unfold Points.pointsExp types; nlinarith
    have g : 2^Points.pointsExp h ≤ countFactor h := Nat.pow_le_pow_right (by decide) e
    unfold scale
    omega
  have hb : b ≤ t^2 := by
    unfold t
    rw [mul_pow]
    refine (bit_budget _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  refine ⟨2^b,t,b,t,?_,?_,ht,le_rfl,Nat.lt_two_pow_self,
    width_lag ht ((kept_length_le _ _).trans hg) le_rfl hb⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · exact_mod_cast (sample_pair I j i hi hk).2.le
    · unfold sample
      rw [List.getD_eq_getElem _ _ hi]
      obtain ⟨u,hu,_,he⟩ := mem_kept.mp (List.getElem_mem hi)
      rw [he]
      exact Int.ofNat_le.mpr (hu.trans_le hg)
  · rw [abs_one]
    exact_mod_cast (show 1 ≤ 2^b from Nat.one_le_two_pow)

end HasseCounting.Stack.Reader
