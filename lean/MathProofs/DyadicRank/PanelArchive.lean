import MathProofs.DyadicRank.PanelFeed
import MathProofs.DyadicRank.SlotSieve

/-! The exclusion product belongs to the actual boards opened by the traversal. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Finset Matrix
variable {n : ℕ} {h : Heap n} {p d : ℕ} {N : Input n} {xs ys vs : List (Fin n)}
variable {o : Order (Fin n)} {v : Image n}

def capture (α : ℕ) (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs
  | 0, _, _ => ()
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    (capture α h d (left vs) a.1,capture α h d (right vs) a.2,
      (chosenRun α h b.1 (left vs)).1,(chosenRun α h b.2 (right vs)).1)

variable (α : ℕ)

theorem divisor_radius_bound (t : Index h p (panel N xs ys).1) :
    let D := (readInt (chosenRun α h p xs).1.divisor).natAbs
    0 < D ∧ D ≤ 2^(Nat.clog 2 (limit (Fin n)) * xs.length) := by
  obtain ⟨hb,hd,_⟩ := chosenRun_read α t
  dsimp only
  rw [hd]
  refine ⟨Int.natAbs_pos.mpr hb.det_ne,?_⟩
  let R := support N xs.toFinset ys.toFinset
  let u := keys (chosenRun α h p xs).1.z.ids
  have hc : u.card ≤ xs.toFinset.card := by simpa only [Fintype.card_coe] using card_le_univ u
  have ht := Bits.divisor_radius R u
  rw [← Int.natCast_natAbs] at ht
  refine (Int.ofNat_le.mp ht).trans ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _).trans
    (Nat.pow_le_pow_right (by positivity) (hc.trans xs.toFinset_card_le))

theorem divisor_bounds (t : Index h p (panel N xs ys).1) :
    let D := (readInt (chosenRun α h p xs).1.divisor).natAbs
    0 < D ∧ D ≤ 2^(perRow (Fin n) * xs.length) := by
  obtain ⟨hp,hw⟩ := divisor_radius_bound α t
  exact ⟨hp,hw.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

theorem capture_radius (t : Represents h d p (route N d vs).1) :
    let D := divisors d vs (capture α h d vs p)
    0 < D ∧ Nat.clog 2 D ≤ d * Nat.clog 2 (limit (Fin n)) * vs.length := by
  induction d generalizing vs p with
  | zero => simp [divisors]
  | succ d ih =>
    simp only [Arena.Represents,Route.route] at t
    obtain ⟨ha,ha'⟩ := ih t.2.1
    obtain ⟨hb,hb'⟩ := ih t.2.2.1
    obtain ⟨hx,hx'⟩ := divisor_radius_bound α t.2.2.2.1
    obtain ⟨hy,hy'⟩ := divisor_radius_bound α t.2.2.2.2
    simp only [capture,divisors]
    refine ⟨Nat.mul_pos (Nat.mul_pos ha hb) (Nat.mul_pos hx hy),?_⟩
    apply Nat.clog_le_of_le_pow
    have bound {a b : ℕ} (h : Nat.clog 2 a ≤ b) : a ≤ 2^b :=
      (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) h)
    refine (Nat.mul_le_mul (Nat.mul_le_mul (bound ha') (bound hb'))
      (Nat.mul_le_mul hx' hy')).trans_eq ?_
    rw [← pow_add, ← pow_add, ← pow_add, ← mul_add, ← mul_add, ← List.length_append, join,
      Nat.succ_mul, add_mul]

theorem capture_bounds (t : Represents h d p (route N d vs).1) :
    let D := divisors d vs (capture α h d vs p)
    0 < D ∧ Nat.clog 2 D ≤ d * perRow (Fin n) * vs.length := by
  obtain ⟨hp,hw⟩ := capture_radius α t
  exact ⟨hp,hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))⟩

variable {q : ℕ} [hp : Fact q.Prime]

theorem chosen_entry (t : Index h p (panel N xs ys).1)
    (hg : q.Coprime (readInt (chosenRun α h p xs).1.divisor).natAbs)
    (x : Fin n) (hx : x ∈ xs.toFinset) (y : Fin n) (hy : y ∈ ys.toFinset) :
    entry (reopen (ZMod q) h p xs (chosenRun α h p xs).1) x y = edge (ZMod q) N x y := by
  obtain ⟨hb,hd,hm⟩ := chosenRun_read α t
  rw [hd] at hg
  rw [reopen,hd,hm,indicator_eq t]
  let R := support N xs.toFinset ys.toFinset
  let u := keys (chosenRun α h p xs).1.z.ids
  have hn : ((gram R u).det : ZMod q) ≠ 0 := by
    intro he
    exact hp.out.coprime_iff_not_dvd.mp hg (Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)))
  let i : xs.toFinset := ⟨x,hx⟩
  have hh := congrArg (fun M : Matrix xs.toFinset (Fin n) ℤ => (M i y : ZMod q)) hb.factor.2.2
  change ((table R u * Pivot.rows (binary R) u) i y : ZMod q) =
    (((gram R u).det • binary R) i y : ZMod q) at hh
  simp only [Matrix.mul_apply, Pivot.rows, submatrix_apply, id_eq, Matrix.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_sum] at hh
  have hz : (binary R i y : ZMod q) = edge (ZMod q) N x y := by
    by_cases h : y ∈ N x <;> simp [R, i, binary, edge, support, List.mem_toFinset.mp hy, h]
  simp only [entry, render, List.map_map, Function.comp_apply, dite_eq_left hx, sum_map_toList]
  change (∑ j : u, ((table R u i j : ZMod q) / (gram R u).det) * (binary R j.val y : ZMod q)) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, hh, mul_div_cancel_left₀ _ hn, hz]

set_option maxHeartbeats 800000 in
theorem capture_holds (e : Ready o N v) (t : Represents v.mem d p (route N d vs).1)
    (hg : q.Coprime (divisors d vs (capture α v.mem d vs p))) :
    Holds (edge (ZMod q) N) d vs (factors (ZMod q) v d vs p (capture α v.mem d vs p)) := by
  induction d generalizing vs p with
  | zero =>
    intro x _ y _
    simp only [factors,lookup,edge,e.mem]
  | succ d ih =>
    simp only [Arena.Represents,Route.route] at t
    simp only [capture,divisors,Nat.coprime_mul_iff_right] at hg
    obtain ⟨⟨hl,hr⟩,hx,hy⟩ := hg
    simp only [capture,factors,Holds]
    exact ⟨ih t.2.1 hl,ih t.2.2.1 hr,chosen_entry α t.2.2.2.1 hx,chosen_entry α t.2.2.2.2 hy⟩

end DyadicRank.Cache.Slots
