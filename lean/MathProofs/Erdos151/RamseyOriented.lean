import MathProofs.Erdos151.RamseyOpposite

/-! Order the two endpoints of the degree-six edge by the sums of
their neighbor degrees. A strict reversal decreases the number
of residual edges by at least one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

local notation "W" => Fin 34 ⊕ Option (Fin 6)
local notation "tag" => @Sum.inr (Fin 34) (Option (Fin 6))
local notation "root" => tag none
local notation "mark" => (fun a : Fin 6 => tag (some a))

variable {X : Fin 34 → Finset (Fin 34)}

def Frozen.Oriented (X : Fin 34 → Finset (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) :=
  (∑ x ∈ row L w, ((X x).card + (L x).card)) ≤ ∑ x, (L x).card

def OrientedShort34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 120 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → Oriented X L w → layerTest 9 6 30 117 130 X L = false

set_option synthInstance.maxSize 2048 in
theorem Frozen.short_data (ok : layerTest 9 6 30 117 130 X L = true)
    (five : (row L w).card = 5) :
    ResidualGraph 120 130 X ∧ ShortRows L ∧ (∀ x, 0 < (L x).card) ∧
      Set.InjOn L ↑(nonprivate L) ∧ Four L w ∧ 38 ≤ ∑ z ∈ row L w, (X z).card := by
  have r : ResidualGraph 118 130 X := (residual_of_layer ok).floor
  have data := short_of_lengths r ok (a := w) (by omega)
  have h := of_layer r (saturated_relax r ok)
  obtain ⟨high,_,small⟩ := h.opposite_five five (short_cross r ok w)
  have pos : ∀ x, 0 < (L x).card := by
    unfold layerTest at ok
    rw [decide_eq_true_eq] at ok
    exact fun x => (ok.1 x).2.1 rfl
  obtain ⟨i,sz,rest⟩ := data.1
  have eq : w = i := by
    by_contra ne
    have := rest w ne
    omega
  subst i
  have p : Short r.graph L w := ⟨h,data,pos,five,rest,small⟩
  have adj (z) : neighborsIn r.graph univ z = X z := by
    ext y
    rw [mem_neighbors]
    exact ⟨And.right,fun e => ⟨mem_univ _,e⟩⟩
  have t : 38 ≤ ∑ z ∈ row L w, (X z).card := by simpa only [links,adj] using high
  exact ⟨r.short120 five t,data,pos,p.inj,p.four,t⟩

theorem Frozen.turn_short (ok : layerTest 9 6 30 117 130 X L = true)
    (five : (row L w).card = 5) (rev : ¬ Oriented X L w) :
    ∃ Y : Fin 34 → Finset (Fin 34), ∃ K : Fin 34 → Finset (Fin 6), ∃ a,
      layerTest 9 6 30 117 130 Y K = true ∧ (row K a).card = 5 ∧
      (∑ i, (Y i).card) + 2 ≤ ∑ i, (X i).card ∧ Oriented Y K a := by
  have r₀ : ResidualGraph 118 130 X := (residual_of_layer ok).floor
  have rel := saturated_relax r₀ ok
  let r := residual_of_layer rel
  let G := rebuild r L
  obtain ⟨small,data,pos,_⟩ := short_data ok five
  have h : Saturated G univ 9 := saturated r rel pos
  have m : mark w ∈ (univ : Finset W) := mem_univ _
  have n : (univ : Finset W).card = 41 := by simp
  have deg : (neighborsIn G univ (mark w)).card = 6 := by rw [mark_degree,five]
  have size : (dual G univ (mark w)).card = 34 := by have := dual_size (G := G) m; omega
  have lb := (h.toThin.away m).no118 size
  have split := h.toThin.mass_split m
  have massG : mass G univ = _ := root_mass r h.toThin
  have opp : rowsum G univ (mark w) = _ := opposite_sum r L w
  unfold Oriented at rev
  obtain ⟨e,count⟩ := mass_even G (dual G univ (mark w))
  have sm := small.upper
  have le : e ≤ 130 := by omega
  have low : 44 ≤ ∑ i, (L i).card := by have := data.2.2.1; omega
  by_contra none
  apply h.extension_count (a := 117) (b := e) m size deg (fun _ => h.min41 n)
    ramsey_eight_counting (by omega) (by omega)
  intro Y K total other
  cases good : layerTest 9 6 30 117 e Y K with
  | false => rfl
  | true =>
    have up := (residual_of_layer good).upper
    obtain ⟨a,sz⟩ := other root (mem_neighbors.mpr ⟨mem_univ _,trivial⟩)
    rw [(root_data r L).1] at sz
    have five' : (row K a).card = 5 := Nat.succ.inj sz
    have ok' := widen le good
    have step : (∑ i, (Y i).card) + 2 ≤ ∑ i, (X i).card := by omega
    have each (x) (_ : x ∈ row K a) := (conditions
      (saturated_relax (residual_of_layer ok').floor ok')).1 x
    have u := sum_le_sum each
    rw [sum_const,smul_eq_mul,five'] at u
    exact (none ⟨Y,K,a,ok',five',step,by unfold Oriented; omega⟩).elim

theorem Frozen.orient120 (ok : layerTest 9 6 30 117 130 X L = true)
    (five : (row L w).card = 5) (m : (∑ i, (X i).card) = 240) : Oriented X L w := by
  by_contra rev
  obtain ⟨_,_,_,good,sz,less,_⟩ := turn_short ok five rev
  have := (short_data good sz).1.lower
  omega

theorem OrientedShort34.short (t : OrientedShort34) : ShortContact34 := by
  intro X r out c L data pos inj w five patt high
  by_cases o : Oriented X L w
  · exact t X r out c L data pos inj w five patt high o
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    obtain ⟨Y,K,a,good,sz,_,orient⟩ := turn_short ok five o
    by_cases inside : Contains34 Y
    · exact good.symm.trans (reject34 inside _)
    obtain ⟨r',data',pos',inj',patt',high'⟩ := short_data good sz
    exact good.symm.trans (t Y r' inside (needs_of_layer good) K data' pos' inj' a sz patt' high' orient)

end Erdos151
