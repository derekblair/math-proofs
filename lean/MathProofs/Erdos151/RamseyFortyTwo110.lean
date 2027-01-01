import MathProofs.Erdos151.RamseyShort108

/-! At 42 incidences a six-entry row must spend a spare unit. The
surcharge applies to each distinct partner, regardless of the
multiplicity of the overlap. At two blanks an exception can only be
another six, and three such rows cannot all spend two expense units. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FortyTwo110
open Frozen Parity104 Short108

variable {A : SimpleGraph Point} {L : Point → Label} {a : Fin 6}

def paid (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) :=
  ∑ y ∈ row L a, Radius108.expense A y

def extraAt (L : Point → Label) (a b : Fin 6) :=
  0 < Gain106.overlap L {a,b} ∧ ((blank L).card = 1 ∨ (row L b).card ≠ 6)

/-- A gain plus overlap of three, rising to four on a charged pair.
A witness f can use any valid lower bound on the restored edge count. -/
def Prices (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b : Fin 6, b ≠ a → (row L a).card = 6 → spare A L a = 0 →
    ∃ f : ℕ, 18 * restoredOrder L {b,a} + 2*f ≤ Gain106.arcs A L {b,a} + 320 ∧
      3 + (if extraAt L a b then 1 else 0) ≤ f + Gain106.overlap L {b,a}

theorem total (h : Thin A univ 8) (m : mass A univ = 262)
    (need : ∀ x, 2 ≤ load A x) (low : ∀ x, 7 ≤ deg A x) (d : DegreeBudget A L 131) :
    (∑ a, paid A L a) ≤ 4 := by
  have all := Radius108.total h m (fun x _ => need x)
  unfold paid
  simp only [row,sum_filter]
  rw [sum_comm]
  have price (x : Point) (_ : x ∈ univ) :
      (∑ a : Fin 6, if a ∈ L x then Radius108.expense A x else 0) ≤
        2 * Radius108.expense A x := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    have cap : deg A x + max 1 (L x).card ≤ 9 := d.1 x
    have := low x
    exact Nat.mul_le_mul_right _ (by omega)
  have t := sum_le_sum price
  rw [← mul_sum,all] at t
  exact t

variable {X : Point → Finset Point} (r : ResidualGraph 131 131 X)

set_option synthInstance.maxSize 2048 in
theorem charge (ok : layerTest 9 6 30 118 134 X L false = true)
    (low : ∀ x, 7 ≤ deg r.graph x) (d : DegreeBudget r.graph L 131)
    (s : (∑ x, (L x).card) = 42) (cost : Prices r.graph L)
    (six : (row L a).card = 6) (free : spare r.graph L a = 0) :
    (blank L).card + ((univ.erase a).filter (extraAt L a)).card ≤ paid r.graph L a := by
  have h := of_layer r ok
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have line (b) (i : b ∈ univ.erase a) :
      12 + (if extraAt L a b then 1 else 0) ≤
        links r.graph (row L a) (row L b) + Gain106.overlap L {b,a} + spare r.graph L b := by
    obtain ⟨f,price,gain⟩ := cost a b (mem_erase.mp i).1 six free
    have := lower h m (a := a) (b := b) price
    omega
  have all := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,← card_filter,sum_add_distrib] at all
  have rest := budget low d
  rw [← add_sum_erase _ _ (mem_univ a)] at rest
  have cap := row_upper r ok six
  unfold paid
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem forced (ok : layerTest 9 6 30 118 134 X L false = true)
    (low : ∀ x, 7 ≤ deg r.graph x) (need : ∀ x, 2 ≤ load r.graph x)
    (d : DegreeBudget r.graph L 131) (s : (∑ x, (L x).card) = 42)
    (pos : 1 ≤ (blank L).card) (cost : Prices r.graph L)
    (six : (row L a).card = 6) : 1 ≤ spare r.graph L a := by
  by_contra! none
  have h := of_layer r ok
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have bound := charge r ok low d s cost six (by omega)
  have cap : paid r.graph L a ≤ 2 := by
    rw [← Radius108.total h.thin m (fun x _ => need x)]
    exact sum_le_sum_of_subset (f := Radius108.expense r.graph) (subset_univ (row L a))
  let R := (univ.erase a).filter fun b => 0 < Gain106.overlap L {a,b}
  have size : 2 ≤ R.card := by
    have := Gain106.partners h a
    rw [six] at this
    exact this
  have two : (blank L).card = 2 := by
    by_contra ne
    have sub : R ⊆ (univ.erase a).filter (extraAt L a) := by
      intro b i
      exact mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2,.inl (by omega)⟩
    have := card_le_card sub
    omega
  have all (b) (i : b ∈ R) : 2 ≤ paid r.graph L b := by
    obtain ⟨j,k⟩ := mem_filter.mp i
    have short : (row L b).card = 6 := by
      by_contra ne
      have p : b ∈ (univ.erase a).filter (extraAt L a) := mem_filter.mpr ⟨j,k,.inr ne⟩
      have := card_pos.mpr ⟨b,p⟩
      omega
    have fees := budget low d
    have fee := single_le_sum (f := spare r.graph L) (fun _ _ => Nat.zero_le _) (mem_univ b)
    have := charge r ok low d s cost short (by omega)
    omega
  have sum := sum_le_sum all
  rw [sum_const,smul_eq_mul] at sum
  have upper := total h.thin m need low d
  rw [← add_sum_erase _ _ (mem_univ a)] at upper
  have sub : R ⊆ univ.erase a := filter_subset _ _
  have := sum_le_sum_of_subset (f := paid r.graph L) sub
  omega

/-- In particular no row is short with two blanks, and at most one
can be short with one blank. -/
theorem count (ok : layerTest 9 6 30 118 134 X L false = true)
    (low : ∀ x, 7 ≤ deg r.graph x) (need : ∀ x, 2 ≤ load r.graph x)
    (d : DegreeBudget r.graph L 131) (s : (∑ x, (L x).card) = 42)
    (pos : 1 ≤ (blank L).card) (cost : Prices r.graph L) :
    (univ.filter fun a => (row L a).card = 6).card + (blank L).card ≤ 2 := by
  let R := univ.filter fun a => (row L a).card = 6
  have all (a) (i : a ∈ R) := forced r ok low need d s pos cost (mem_filter.mp i).2
  have sum := sum_le_sum all
  rw [sum_const,smul_eq_mul,mul_one] at sum
  have := sum_le_sum_of_subset (f := spare r.graph L) (subset_univ R)
  have := budget low d
  change R.card + _ ≤ 2
  omega

end Erdos151.MarkSums.FortyTwo110
