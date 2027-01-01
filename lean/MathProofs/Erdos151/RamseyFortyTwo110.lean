import MathProofs.Erdos151.RamseyShort108
import MathProofs.Erdos151.RamseyNames
import MathProofs.Erdos151.RamseyLinks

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

/-- Additional edge floors through a six that spends no spare. At
order 28 the existing pair inequality suffices. -/
def Floors (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b : Fin 6, b ≠ a → (row L a).card = 6 → spare A L a = 0 →
    let n := restoredOrder L {b,a}
    let m := Gain106.arcs A L {b,a}
    (n = 24 → 2*59 ≤ m) ∧ (n = 25 → 2*68 ≤ m) ∧ (n = 26 → 2*77 ≤ m) ∧
    (n = 27 → 2*85 ≤ m) ∧ (n = 27 → (blank L).card = 1 → 2*86 ≤ m)

theorem single (h : Rows A L) (small : ∀ x, (L x).card ≤ 2)
    (full : (once L).card = 24) {b : Fin 6} (ne : b ≠ a) :
    Gain106.overlap L {b,a} ≤ 1 := by
  have eq (x : Point) (i : ({b,a} : Label) ⊆ L x) : L x = {b,a} :=
    (eq_of_subset_of_card_le i (by rw [card_pair_eq_two_iff.mpr ne]; exact small x)).symm
  unfold Gain106.overlap
  apply card_le_one_iff.mpr
  intro x y i j
  have u := eq x (mem_filter.mp i).2
  have v := eq y (mem_filter.mp j).2
  by_contra diff
  have bad := h.duplicate diff (u.trans v.symm)
    (by rw [u,card_pair_eq_two_iff.mpr ne]) (show b ∈ L x by rw [u]; exact mem_insert_self _ _)
  rw [h.private_full full b] at bad
  omega

set_option maxHeartbeats 1200000 in
theorem prices (h : Rows A L) (small : ∀ x, (L x).card ≤ 2)
    (full : (blank L).card = 1 → (once L).card = 24)
    (long : ∀ b, 6 ≤ (row L b).card) (p : PairFloors A L) (cost : Floors A L) :
    Prices A L := by
  intro a b ne six free
  have union : restoredOrder L {b,a} + (row L b).card + (row L a).card =
      38 + Gain106.overlap L {b,a} := Gain106.union_size L b a
  have lo := long b
  have hi := h.thin.cap _ (subset_univ _) (h.row_ind b)
  have one : (blank L).card = 1 → Gain106.overlap L {b,a} ≤ 1 :=
    fun t => single h small (full t) ne
  obtain ⟨top,base⟩ := p {b,a} (mem_powersetCard.mpr
    ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)
  have data := cost a b ne six free
  dsimp only at data
  obtain ⟨at24,at25,at26,at27,better⟩ := data
  unfold extraAt
  rw [pair_comm a b]
  by_cases early : restoredOrder L {b,a} ≤ 26
  · refine ⟨3,?_,?_⟩
    · rcases (show restoredOrder L {b,a} = 24 ∨ restoredOrder L {b,a} = 25 ∨
          restoredOrder L {b,a} = 26 by omega) with eq|eq|eq
      · have := at24 eq
        omega
      · have := at25 eq
        omega
      have := at26 eq
      omega
    split <;> omega
  by_cases mid : restoredOrder L {b,a} = 27
  · by_cases t : (blank L).card = 1
    · have := better mid t
      refine ⟨3,by omega,?_⟩
      split <;> omega
    have := at27 mid
    refine ⟨2,by omega,?_⟩
    split <;> omega
  have eq : restoredOrder L {b,a} = 28 := by omega
  have bonus : pairBonus L {b,a} = 1 := by
    simp [pairBonus,eq,DeepFloors.base,ActiveCuts.seven]
  have loss : pairLoss L {b,a} = 0 := by simp [pairLoss,eq]
  rw [bonus,loss,mul_zero,add_zero] at base
  refine ⟨1,base,?_⟩
  split <;> omega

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
