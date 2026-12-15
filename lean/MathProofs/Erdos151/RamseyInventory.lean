import MathProofs.Erdos151.RamseyBlanks
import MathProofs.Erdos151.RamseyFour

/-! Refine the four outstanding tests. The short case has four
possible inventories. All long cases use the same bounds on empty
and private groups, including the extra restrictions at 132. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {X : Fin 34 → Finset (Fin 34)}

theorem Frozen.Rows.singleton_count (h : Rows A L) :
    68 ≤ (∑ i, (L i).card) + 2 * (blank L).card + (once L).card ∧
    (once L).card ≤ 24 := by
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      2 ≤ (L x).card + (if (L x).card = 0 then 2 else 0) +
        if x ∈ once L then 1 else 0 := by
    simp only [mem_once]
    split <;> split <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,univ_inter] at t
  have u := sum_le_sum (s := univ) fun i _ => h.private_cap i
  rw [← Frozen.private_total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at u
  unfold blank
  omega

theorem Frozen.layer_lower (ok : layerTest 9 6 30 118 134 X L false = true) :
    312 ≤ (∑ i, (X i).card) + 2 * ∑ i, (L i).card := by
  let r := residual_of_layer ok
  let G := rebuild r L
  let o : Fin 34 ⊕ Option (Fin 6) := Sum.inr none
  let tag : Fin 6 → Fin 34 ⊕ Option (Fin 6) := fun a => Sum.inr (some a)
  have thin : Thin G univ 9 := rebuild_thin ok r
  have nb : neighborsIn G univ o = univ.image tag := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_neighbors,G,o,tag,rebuild,edges]
  have inj : Function.Injective tag := fun _ _ e => Option.some.inj (Sum.inr.inj e)
  have eq := thin.mass_split (mem_univ o)
  have root : mass G (dual G univ o) = ∑ i, (X i).card := (root_data r L).2
  have md (a) (_ : a ∈ (univ : Finset (Fin 6))) :
      (neighborsIn G univ (tag a)).card = (row L a).card + 1 := mark_degree r L a
  rw [root,rowsum,nb,sum_image inj.injOn,sum_congr rfl md,sum_add_distrib,sum_rows,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eq
  have b := (edge_bounds 9 (by decide) thin).2
  rw [show (univ : Finset (Fin 34 ⊕ Option (Fin 6))).card = 41 by simp] at b
  change 324 ≤ mass G univ at b
  omega

def LongInventory (L : Fin 34 → Finset (Fin 6)) (m : ℕ) : Prop :=
  LongRows L m ∧
  312 ≤ m + 2 * ∑ i, (L i).card ∧
  68 ≤ (∑ i, (L i).card) + 2 * (blank L).card + (once L).card ∧
  (once L).card ≤ 24 ∧
  (6 ≤ (blank L).card → (once L).card + (blank L).card ≤ 28) ∧
  ((blank L).card = 5 → (once L).card = 24 → twice L = ∅ ∧ m ≤ 262) ∧
  (264 ≤ m → (blank L).card = 4 → 37 ≤ ∑ i, (L i).card)

theorem Frozen.inventory (ok : layerTest 9 6 30 118 134 X L false = true)
    (rows : LongRows L (∑ i, (X i).card)) : LongInventory L (∑ i, (X i).card) := by
  have r := residual_of_layer ok
  have h := of_layer r ok
  obtain ⟨low,up⟩ := h.singleton_count
  refine ⟨rows,layer_lower ok,low,up,h.blank_many,?_,?_⟩
  · intro five full
    exact ⟨h.five_blanks five (h.private_full full),r.mass_eq ▸ h.blank_five_bound five full⟩
  · intro high four
    by_contra! small
    have long (a) := (rows.1 a).1
    have t := sum_le_sum (s := univ) fun a _ => long a
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at t
    rw [← r.mass_eq] at high
    exact (h.profile_of_counts long high four (by rw [← Frozen.private_total]; omega)
      (by omega)).impossible

def FourTest34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → layerTest 9 6 30 117 130 X L = false

set_option synthInstance.maxSize 2048 in
theorem FourTest34.short (test : FourTest34) : ShortTest34 := by
  intro X r out c L data
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    obtain ⟨w,five,rest⟩ := data.1
    have h := of_layer r (saturated_relax r ok)
    obtain ⟨high,_,small⟩ := h.opposite_five five (short_cross r ok w)
    have pos : ∀ x, 0 < (L x).card := by
      unfold layerTest at ok
      rw [decide_eq_true_eq] at ok
      exact fun x => (ok.1 x).2.1 rfl
    have p : Short r.graph L w := ⟨h,data,pos,five,rest,small⟩
    have eq (z) : neighborsIn r.graph univ z = X z := by
      ext y
      rw [mem_neighbors]
      exact ⟨And.right,fun e => ⟨mem_univ _,e⟩⟩
    apply ok.symm.trans
    apply test X r out c L data pos p.inj w five p.four
    simpa only [links,eq] using high

def InventoryTest34 (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph lo hi X → ¬ Contains34 X →
    ∀ L : Fin 34 → Finset (Fin 6), LongInventory L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

theorem InventoryTest34.outside {lo hi} (h : InventoryTest34 lo hi) : Outside34 lo hi := by
  intro X r out L rows
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true => exact ok.symm.trans (h X r out L (inventory ok rows))

structure InventoryTests34 : Prop where
  short : FourTest34
  sparse : InventoryTest34 118 130
  first : InventoryTest34 131 131
  second : InventoryTest34 132 132

theorem InventoryTests34.outside (h : InventoryTests34) : OutsideTests34 :=
  ⟨h.short.short,h.sparse.outside,h.first.outside,h.second.outside⟩

theorem bound_from_inventory {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : InventoryTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_outside G hk n h t.outside

end Erdos151
