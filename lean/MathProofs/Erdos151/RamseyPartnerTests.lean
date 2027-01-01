import MathProofs.Erdos151.RamseyFiveEnd

/-! The new long-row tests exclude the five-blank, twenty-two
singleton, thirty-six incidence case throughout the range. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.exact_labels (five : (blank L).card = 5) (p : (once L).card = 22)
    (tot : (∑ x, (L x).card) = 36) :
    (twice L).card = 7 ∧ ∀ i, (L i).card ≤ 2 := by
  have lo := double_count L
  have t := sum_le_sum (s := univ) fun x _ =>
    (show (if x ∈ blank L then 1 else 0) + (if x ∈ once L then 1 else 0) +
      (if x ∈ twice L then 1 else 0) ≤ 1 by
      simp only [blank,mem_once,twice,mem_filter,mem_univ,true_and]; split_ifs <;> omega)
  simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at t
  refine ⟨by omega,?_⟩
  intro i
  by_contra! big
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      2 ≤ (L x).card + (if x ∈ blank L then 2 else 0) + if x ∈ once L then 1 else 0 := by
    simp only [blank,mem_once,mem_filter,mem_univ,true_and]; split_ifs <;> omega
  have u := sum_lt_sum each ⟨i,mem_univ _,by omega⟩
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at u
  omega

theorem Frozen.Rows.two_small (h : Rows A L) (c : CoversBlanks A L)
    (five : (blank L).card = 5) (p : (once L).card = 22)
    (small : (∑ x, (L x).card) ≤ 37) :
    ∃ w v, w ≠ v ∧ (group L w).card = 3 ∧ (group L v).card = 3 ∧
      ∀ i ∈ rest w v, (group L i).card = 4 := by
  have low (i) := h.five_groups c five small (by omega) i
  obtain ⟨w,d⟩ := small_group (show (once L).card < 24 by omega)
  have g : (group L w).card = 3 := by have := low w; omega
  have another : ∃ v, v ≠ w ∧ (group L v).card = 3 := by
    by_contra! no
    have u := sum_le_sum (s := univ.erase w) fun i m => (show 4 ≤ (group L i).card by
      have := low i; have := no i (mem_erase.mp m).1; omega)
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
    rw [private_total,← add_sum_erase _ _ (mem_univ w)] at p
    omega
  obtain ⟨v,ne,size⟩ := another
  refine ⟨w,v,ne.symm,g,size,?_⟩
  intro i m
  have vm : v ∈ univ.erase w := mem_erase.mpr ⟨ne,mem_univ _⟩
  have n : (rest w v).card = 4 := by
    rw [rest,card_erase_of_mem vm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have u := sum_le_sum (s := (rest w v).erase i) fun k _ => h.private_cap k
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,n] at u
  unfold rest at m u
  rw [private_total,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ vm,
    ← add_sum_erase _ _ m] at p
  have := h.private_cap i
  omega

theorem Frozen.Rows.five_min (h : Rows A L) (c : CoversBlanks A L) (seen : SeesRows A L)
    (long : ∀ i, 6 ≤ (row L i).card) (five : (blank L).card = 5) (p : (once L).card = 22) :
    37 ≤ ∑ x, (L x).card := by
  by_contra! small
  have t := sum_le_sum (s := univ) fun i _ => long i
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at t
  have eq : (∑ x, (L x).card) = 36 := by omega
  have len (i) : (row L i).card = 6 := by
    have u := sum_le_sum (s := univ.erase i) fun k _ => long k
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
    rw [← sum_rows,← add_sum_erase _ _ (mem_univ i)] at eq
    have := long i
    omega
  obtain ⟨w,v,d,a,b,full⟩ := h.two_small c five p (by omega)
  obtain ⟨pairs,two⟩ := exact_labels five p eq
  exact (TwoSmall.mk h seen five pairs two len d a b full).impossible

variable {X : Fin 34 → Finset (Fin 34)}

def PartnerInventory (L : Fin 34 → Finset (Fin 6)) (m : ℕ) : Prop :=
  BoundaryInventory L m ∧
  ((blank L).card = 5 → (once L).card = 22 → 37 ≤ ∑ x, (L x).card) ∧
  ((blank L).card = 5 → (∑ x, (L x).card) ≤ 37 → ∀ i, (once L).card ≤ 19 + (group L i).card) ∧
  ((blank L).card = 6 → (once L).card = 20 → (∑ x, (L x).card) = 36 →
    ∀ i, 3 ≤ (group L i).card)

theorem Frozen.partner_inventory (ok : layerTest 9 6 30 118 134 X L false = true)
    (inv : BoundaryInventory L (∑ i, (X i).card)) : PartnerInventory L (∑ i, (X i).card) := by
  have r := residual_of_layer ok
  have h := of_layer r ok
  have c := covers_blanks ok
  have long (i) := (inv.1.1.1.1 i).1
  have seen : SeesRows r.graph L := by
    intro x i no
    obtain ⟨y,m,u⟩ := (conditions ok).2.2.2.1 x i no
    exact ⟨y,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,m⟩⟩
  refine ⟨inv,h.five_min c seen long,?_,fun six p s => (SixTwenty.mk h c six p long s).groups⟩
  intro five small i
  have p : (once L).card ≤ 22 := by
    have up := inv.1.1.2.2.2.1
    by_contra! bad
    by_cases eq : (once L).card = 23
    · have := (inv.2.1 five eq).2.1
      omega
    have no := h.five_blanks five (h.private_full (by omega))
    have count := double_count L
    rw [no,card_empty] at count
    omega
  exact h.five_groups c five small p i

def PartnerTest34 (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ∀ r : ResidualGraph lo hi X, ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → (∀ x, (X x).card = 7) ∧
      ∀ v, Sharp26 r.graph (dual r.graph univ v)) →
    ∀ L : Fin 34 → Finset (Fin 6), PartnerInventory L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

theorem PartnerTest34.boundary {lo hi} (t : PartnerTest34 lo hi) : BoundaryTest34 lo hi := by
  intro X r out reg L inv
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true => exact ok.symm.trans (t X r out reg L (partner_inventory ok inv))

structure PartnerTests34 : Prop where
  short : OrientedShort34
  sparse : PartnerTest34 119 130
  first : PartnerTest34 131 131
  second : PartnerTest34 132 132

theorem PartnerTests34.boundary (h : PartnerTests34) : BoundaryTests34 :=
  ⟨h.short,h.sparse.boundary,h.first.boundary,h.second.boundary⟩

theorem bound_from_partners {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : PartnerTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_boundary G hk n h t.boundary

end Erdos151
