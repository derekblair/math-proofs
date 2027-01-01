import MathProofs.Erdos151.RamseyMass103
import MathProofs.Erdos151.RamseyRemaining

/-! At 130 edges the bound of eight on every neighbor's degree
supplies the low-degree part of the deletion inequality. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.CutFloor104
open CutFloor103

abbrev V := Fin 34
variable {A : SimpleGraph V}

def tight68 (A : SimpleGraph V) (x : V) : Prop :=
  (neighborsIn A univ x).card = 8 ∧ mass A (dual A univ x) = 136

private theorem line (h : Thin A univ 8) (m : mass A univ = 260)
    (seven : At A 7 152) (eight : At A 8 136) (x : V) :
    let d := (neighborsIn A univ x).card
    16*d + 138 + 12*(if d ≤ 5 then 1 else 0) + 2*(if d = 6 then 1 else 0) ≤
      mass A (dual A univ x) + 2*(d*d) + 2*(if tight68 A x then 1 else 0) := by
  have top := h.deg (mem_univ x)
  have bound : rowsum A univ x ≤ (neighborsIn A univ x).card * 8 := by
    have t := sum_le_sum (s := neighborsIn A univ x) fun y _ => h.deg (mem_univ y)
    simpa only [rowsum,sum_const,smul_eq_mul] using t
  have split := h.mass_split (mem_univ x)
  dsimp only
  by_cases low : (neighborsIn A univ x).card ≤ 6
  · have check : ∀ d ≤ 6, 16*d + 138 + 12*(if d ≤ 5 then 1 else 0) +
        2*(if d = 6 then 1 else 0) + 16*d ≤ 260 + 2*(d*d) := by decide
    have := check _ low
    omega
  rcases (show (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8
    by omega) with d|d
  · have := seven x d
    rw [d]
    split_ifs <;> omega
  have := eight x d
  obtain ⟨_,even⟩ := mass_even A (dual A univ x)
  unfold tight68
  rw [d]
  split_ifs <;> omega

/-- Six cuts, with a surcharge for every vertex of degree at most six. -/
theorem many (h : Thin A univ 8) (m : mass A univ = 260)
    (seven : At A 7 152) (eight : At A 8 136) :
    6 + 6*(univ.filter fun x => (neighborsIn A univ x).card ≤ 5).card +
        (univ.filter fun x => (neighborsIn A univ x).card = 6).card ≤
      (univ.filter (tight68 A)).card := by
  have a := sum_le_sum (s := univ) fun x _ => line h m seven eight x
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,
    card_univ,Fintype.card_fin] at a
  rw [← rowsum_total] at a
  have eq := sum_congr (s₁ := univ) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,m] at eq
  unfold mass at m
  change 6 + 6*(univ.filter fun x => (neighborsIn A univ x).card ≤ 5).card +
        (univ.filter fun x => (neighborsIn A univ x).card = 6).card ≤
      (univ.filter fun x => tight68 A x).card
  omega

def Test67 : Prop :=
  ∀ {lo hi : ℕ} {X : V → Finset V} (r : ResidualGraph lo hi X) (v : V),
    (neighborsIn r.graph univ v).card = 8 → mass r.graph (dual r.graph univ v) = 134 →
    Contains34 X

def Test68 (e : ℕ) : Prop :=
  ∀ {X : V → Finset V} (r : ResidualGraph e e X) (v : V), tight68 r.graph v → Contains34 X

private theorem raise (first : Test67) {lo hi : ℕ} {X : V → Finset V}
    (r : ResidualGraph lo hi X) (out : ¬ Contains34 X) (eight : At r.graph 8 134) :
    At r.graph 8 136 := by
  intro x d
  have := eight x d
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! small
  exact out (first r x d (by omega))

theorem at130 (first : Test67) (second : Test68 130) {X : V → Finset V}
    (r : ResidualGraph 130 130 X) (seven : At r.graph 7 152) (eight : At r.graph 8 134) :
    Contains34 X := by
  by_contra out
  have m : mass r.graph univ = 260 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have := many r.thin34 m seven (raise first r out eight)
  obtain ⟨x,i⟩ := card_pos.mp
    (show 0 < (univ.filter (tight68 r.graph)).card by omega)
  exact out (second r x (mem_filter.mp i).2)

theorem census (floors : CutFloor103.Inputs) (first : Test67) (second : Test68 130) : Census34 := by
  intro X minimal
  have r := minimal.1
  by_contra out
  obtain ⟨six,seven,eight⟩ := floors r out
  have low := mass260 r.thin34 six seven (raise first r out eight)
  rw [r.mass_eq] at low
  have t : ResidualGraph 130 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  exact out (at130 first second t seven eight)

end Erdos151.CutFloor104
