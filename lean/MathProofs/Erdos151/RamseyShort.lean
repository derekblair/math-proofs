import MathProofs.Erdos151.RamseyLong

/-! Separate the saturated cases with a five-entry row from the
long-row test. Only one further entry can be missing among the
remaining five rows, each of which has room for eight vertices. -/
open Finset
namespace Erdos151
open Frozen

def ShortRows (L : Fin 34 → Finset (Fin 6)) : Prop :=
  (∃ a, (row L a).card = 5 ∧ ∀ b, b ≠ a → 7 ≤ (row L b).card ∧ (row L b).card ≤ 8) ∧
  (∀ a, 3 ≤ (group L a).card ∧ (group L a).card ≤ 4) ∧
  ((∑ x, (L x).card) = 44 ∨ (∑ x, (L x).card) = 45) ∧
  (23 ≤ (once L).card ∧ (once L).card ≤ 24) ∧
  (∑ x, ((L x).card - 2)) + 68 = (∑ x, (L x).card) + (once L).card

def ShortTest34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      layerTest 9 6 30 117 130 X L = false

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

set_option synthInstance.maxSize 2048 in
theorem saturated_relax (r : ResidualGraph 118 130 X)
    (ok : layerTest 9 6 30 117 130 X L = true) :
    layerTest 9 6 30 118 134 X L false = true := by
  unfold layerTest at *
  rw [decide_eq_true_eq] at ok ⊢
  obtain ⟨d,e,p,c,w,_,_,u,i⟩ := ok
  exact ⟨fun x => ⟨(d x).1,by simp,(d x).2.2⟩,e,p,c,w,by simp,r.lower,by omega,i⟩

theorem long_of_lengths (ok : layerTest 9 6 30 118 134 X L false = true)
    (long : ∀ a, 6 ≤ (row L a).card) : LongRows L (∑ i, (X i).card) := by
  have r := residual_of_layer ok
  have h := Frozen.of_layer r ok
  rw [← r.mass_eq]
  refine ⟨fun a => ⟨long a,h.private_cap a⟩,?_,h.budget,?_,h.rich_lower⟩
  · have := h.blanks.excludes (ramsey_four _)
    omega
  · rw [Frozen.once,card_biUnion (Frozen.group_partition L)]
    exact h.mass_private

set_option synthInstance.maxSize 2048 in
theorem short_of_lengths (r : ResidualGraph 118 130 X)
    (ok : layerTest 9 6 30 117 130 X L = true)
    {a : Fin 6} (short : (row L a).card < 6) : ShortRows L := by
  have h := Frozen.of_layer r (saturated_relax r ok)
  unfold layerTest at ok
  rw [decide_eq_true_eq] at ok
  have pos (x) := (ok.1 x).2.1 rfl
  have len (b) : 6 ≤ (row L b).card + 1 ∧ (row L b).card + 1 ≤ 9 := ok.2.2.2.2.1 b
  have five : (row L a).card = 5 := by have := len a; omega
  have total : 44 ≤ ∑ x, (L x).card := by
    have := ok.2.2.2.2.2.1 rfl
    omega
  have upper (T : Finset (Fin 6)) : (∑ b ∈ T, (row L b).card) ≤ T.card * 8 := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := T) (fun b _ => Nat.le_of_succ_le_succ (len b).2))
  have le := upper (univ.erase a)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  have eq := sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  have room : (∑ x, (L x).card) ≤ 45 := by omega
  have private_eq : (once L).card = ∑ a, (group L a).card :=
    card_biUnion (group_partition L)
  have groups (T : Finset (Fin 6)) : (∑ b ∈ T, (group L b).card) ≤ T.card * 4 := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := T) (fun b _ => h.private_cap b))
  have limit := groups univ
  rw [card_univ,Fintype.card_fin] at limit
  have balance : (∑ x, ((L x).card - 2)) + 68 = (∑ x, (L x).card) + (once L).card := by
    have count (x : Fin 34) (_ : x ∈ (univ : Finset (Fin 34))) :
        (L x).card - 2 + 2 = (L x).card + if (L x).card = 1 then 1 else 0 := by
      have := pos x
      split <;> omega
    have u : (univ.filter fun x => (L x).card = 1) = once L := by ext; simp [mem_once]
    have t := sum_congr rfl count
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
      ← card_filter,u] at t
    exact t
  refine ⟨⟨a,five,?_⟩,?_,by omega,by omega,balance⟩
  · intro b ne
    have t := mem_erase.mpr ⟨ne,mem_univ _⟩
    have l := upper ((univ.erase a).erase b)
    rw [card_erase_of_mem t,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at l
    rw [← add_sum_erase _ _ t] at eq
    have := len b
    omega
  · intro b
    have t := groups (univ.erase b)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
    rw [← add_sum_erase _ _ (mem_univ b)] at private_eq
    exact ⟨by omega,h.private_cap b⟩

end Erdos151
