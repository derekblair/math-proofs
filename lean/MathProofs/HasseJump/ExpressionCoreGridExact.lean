import MathProofs.HasseJump.ExpressionCoreGridPalette
import MathProofs.HasseJump.ExpressionCoreGridOrderRows

/-! # Separating the exponent for rank enumeration from that for hints

For fixed j and a, a second test can certify connected components where
the optimum is at most j and the two-step neighbourhoods are small
enough. It asks for no hints and uses exponent j+a. The generator keeps
its original exponent and thus its original meaning of a hard support.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Slots.Syntax
open Profiles (target width quotient)
open Exterior (Fast Tapes Orders fast_input)
open Parts (part)

/-- R bounds each two-step neighbourhood. The bound may grow with the input. -/
def Light (d : Bool) (j a : ℕ) (p : Poset) :=
  let k := width d p
  k ≤ j ∧ ∃ R, Radius p R ∧ 2^(k*R+1) ≤ 2^(k*k) * (p.code.N+1)^a

section
variable {d : Bool} {j a D : ℕ} {p : Poset}

theorem light_of_degree (le : width d p ≤ j) (deg : Degree p D)
    (small : 2^(j*(D*(D+1))) ≤ (p.code.N+1)^a) : Light d j a p := by
  have pos := Parts.width_pos p d
  have one := Nat.mul_le_mul pos pos
  refine ⟨le,_,deg.radius,?_⟩
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) one)
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le)).trans small)

theorem light_fixed (le : width d p ≤ j) (deg : Degree p D) :
    Light d j (j*(D*(D+1))) p := by
  by_cases pos : 0 < p.code.N
  · exact light_of_degree le deg (Nat.pow_le_pow_left (by omega) _)
  have zero : Degree p 0 := fun x => (pos (Nat.zero_lt_of_lt x.isLt)).elim
  apply light_of_degree le zero
  rw [zero_mul,mul_zero,pow_zero]
  exact Nat.pow_pos (Nat.succ_pos _)

theorem light_tail {m n L : ℕ} (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
    (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) (le : m ≤ L) (d : Bool) :
    Light d (max 1 L + 2) ((max 1 L + 2)*20) p := by
  have bound := (linear_palette f adj d).trans (Nat.add_le_add_right (max_le_max_left 1 le) 2)
  exact light_fixed bound (degree_of_tail f adj)

theorem Light.few (h : Light d j a p) (con : Connected p) :
    mass p (width d p) ≤ allowance d (j+a) p := by
  obtain ⟨le,R,rad,cap⟩ := h
  have guide := (Probe.Table.improved_bounds d p).1
  have sq : 2^(width d p * width d p) ≤ 2^square d p :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul guide guide)
  refine (mass_bound con rad (width d p)).trans ?_
  rw [allowance,pow_add (p.code.N+1) j a,← mul_assoc,mul_comm (2 ^ square d p),mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) le)
    (cap.trans (Nat.mul_le_mul_right _ sq))

end

variable (d : Bool) (e l j a : ℕ)

/-- A small list at the optimum suffices for an actual positive bit.
The test uses the palette of its returned tape, without knowing the optimum. -/
theorem certify (p : Poset) (few : mass p (width d p) ≤ allowance d e p) :
    (inspect d e natural (fun _ => []) p).1 = true := by
  apply (inspect_iff d e _ _ _).mpr
  right
  rw [rank_exact d e _ _ _ few]
  exact (mass_mono p (Nat.sub_le _ _)).trans few

def widen (p : Poset) : Bool × Source :=
  let old := screen d e natural (automatic l) p
  bif old.1 then old else inspect d (j+a) natural (fun _ => []) p

theorem widen_sound : Sound d (widen d e l j a) := by
  intro p h
  simp only [widen] at h ⊢
  cases hit : (screen d e natural (automatic l) p).1 with
  | true => exact screen_sound d e natural (automatic l) p hit
  | false =>
    rw [hit,Bool.cond_false] at h
    exact inspect_sound d (j+a) natural (fun _ => []) p h

theorem widen_time (M : CostModel) : Fast M d (fun _ => True) (widen d e l j a) := by
  have start := fast_input M d (fun _ => True)
  have old := screen_time d e natural (automatic l) (natural_time d M)
    (start.post (pts_automatic l))
  have extra := inspect_time d (j+a) natural (fun _ => []) (natural_time d M)
    (start.post (PTS.const []))
  have choose : PTS M fun s : (Bool × Source) × (Bool × Source) =>
      bif s.1.1 then s.1 else s.2 := PTS.cond' PTS.fst.fst' PTS.fst PTS.snd
  exact (old.pair extra).post choose

theorem widen_miss {p : Poset} (h : (widen d e l j a p).1 = false) :
    (screen d e natural (automatic l) p).1 = false ∧
    allowance d (j+a) p < mass p (width d p) := by
  simp only [widen] at h
  cases hit : (screen d e natural (automatic l) p).1 with
  | true => simp only [hit,Bool.cond_true] at h; contradiction
  | false =>
    rw [hit,Bool.cond_false] at h
    exact ⟨rfl,lt_of_not_ge (fun small => Bool.eq_false_iff.mp h (certify d (j+a) p small))⟩

private theorem narrow {M : CostModel} {A B : Poset → Prop} (h : Tapes M d A id)
    (sub : ∀ p, B p → A p) : Tapes M d B id := by
  obtain ⟨w,fast,spec⟩ := h
  exact ⟨w,restrict_fast fast sub,fun p m => spec p (sub p m)⟩

/-- The extra search can use an arbitrarily large fixed degree, independently
of the cap defining the hard supports for which hints are requested. -/
theorem sharpened (M : CostModel) :
    Tapes M d (fun _ => True) id ↔
      Help d e l M (fun p => remains d e l p ∧ ¬ Light d j a p) := by
  rw [← help_iff]
  refine ⟨fun h => narrow d h (fun _ _ => trivial),fun h => ?_⟩
  apply (reduction (widen_sound d e l j a) (widen_time d e l j a M)).mpr
  refine narrow d h ?_
  intro p hp
  obtain ⟨miss,big⟩ := widen_miss d e l j a hp.2.2
  exact ⟨⟨hp.1,hp.2.1,miss⟩,fun light => big.not_ge (light.few hp.1)⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
