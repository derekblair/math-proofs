import MathProofs.Erdos151.RamseyPartnerTests

/-! Two more edge floors for triangle-free graphs with independence
number at most six would remove 119 and 120 residual edges. Either pair
below raises the floors at 26, 27 and 28 vertices by averaging over vertex
deletions. Those floors raise the bound at 34 vertices to 121 edges. The
two floors are hypotheses here and are not proved. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

/-- At least `e` edges on `n` vertices without triangles or independent sets of seven. -/
def SixFloor (n e : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] {G : SimpleGraph W} {S : Finset W},
    Thin G S 6 → S.card = n → 2 * e ≤ mass G S

/-- Either pair of improved floors suffices. -/
def SevenFloors : Prop :=
  (SixFloor 19 37 ∧ SixFloor 20 44) ∨ (SixFloor 20 44 ∧ SixFloor 21 51)

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {k n a b : ℕ}

/-- Average over vertex deletions, with any valid floor for the deleted sets. -/
theorem Thin.floor_line (f : ℕ → ℕ) (h : Thin G S (k + 1)) (nS : S.card = n)
    (floor : ∀ v ∈ S, 2 * f (dual G S v).card ≤ mass G (dual G S v))
    (c : ℕ) (small : ∀ v ∈ S, (dual G S v).card < c)
    (line : ∀ d ≤ k + 1, n - (d + 1) < c → a * d + b ≤ 2 * f (n - (d + 1)) + 2 * (d * d)) :
    n * b ≤ (n - a) * mass G S := by
  subst nS
  apply h.line_bound
  intro v m
  have size := dual_size (G := G) m
  have l := line _ (h.deg m) (by have := small v m; omega)
  rw [show S.card - ((neighborsIn G S v).card + 1) = (dual G S v).card by omega] at l
  exact l.trans (Nat.add_le_add_right (floor v m) _)

variable [Fintype V]

/-- The floors with e(3,7,19) ≥ 37 and e(3,7,20) ≥ 44. -/
def firstSix (c : ℕ) : ℕ := if c = 19 then 37 else if c = 20 then 44 else edgeFloor 6 c

/-- The floors with e(3,7,20) ≥ 44 and e(3,7,21) ≥ 51. -/
def secondSix (c : ℕ) : ℕ := if c = 20 then 44 else if c = 21 then 51 else edgeFloor 6 c

/-- The lifted floors at 26, 27 and 28 vertices with independence number at most seven. -/
def liftedSeven (c : ℕ) : ℕ :=
  if c = 26 then 71 else if c = 27 then 80 else if c = 28 then 87 else edgeFloor 7 c

theorem Thin.first_six (f : SixFloor 19 37) (g : SixFloor 20 44) (r : Thin G T 6) :
    2 * firstSix T.card ≤ mass G T := by
  unfold firstSix
  split_ifs with x y
  · exact f r x
  · exact g r y
  · exact (edge_bounds 6 (by decide) r).2

theorem Thin.second_six (f : SixFloor 20 44) (g : SixFloor 21 51) (r : Thin G T 6) :
    2 * secondSix T.card ≤ mass G T := by
  unfold secondSix
  split_ifs with x y
  · exact f r x
  · exact g r y
  · exact (edge_bounds 6 (by decide) r).2

theorem Thin.lifted_seven (F : SevenFloors) (h : Thin G S 7) :
    2 * liftedSeven S.card ≤ mass G S := by
  have small (v) (m : v ∈ S) := (edge_bounds 6 (by decide) (h.away m)).1
  obtain ⟨_,even⟩ := mass_even G S
  unfold liftedSeven
  split_ifs with x y z
  · rcases F with ⟨f,g⟩|⟨f,g⟩
    · have := h.floor_line firstSix x (fun _ m => (h.away m).first_six f g) _ small
        (a := 8) (b := 98) (by decide)
      omega
    · have := h.floor_line secondSix x (fun _ m => (h.away m).second_six f g) _ small
        (a := 6) (b := 108) (by decide)
      omega
  · rcases F with ⟨f,g⟩|⟨f,g⟩
    · have := h.floor_line firstSix y (fun _ m => (h.away m).first_six f g) _ small
        (a := 12) (b := 88) (by decide)
      omega
    · have := h.floor_line secondSix y (fun _ m => (h.away m).second_six f g) _ small
        (a := 8) (b := 112) (by decide)
      omega
  · rcases F with ⟨f,g⟩|⟨f,g⟩
    · have := h.floor_line firstSix z (fun _ m => (h.away m).first_six f g) _ small
        (a := 15) (b := 80) (by decide)
      omega
    · have := h.floor_line secondSix z (fun _ m => (h.away m).second_six f g) _ small
        (a := 8) (b := 124) (by decide)
      omega
  · exact (edge_bounds 7 (by decide) h).2

theorem Thin.floor121 (F : SevenFloors) (h : Thin G S 8) (n : S.card = 34) :
    242 ≤ mass G S := by
  have := h.floor_line liftedSeven n (fun _ m => (h.away m).lifted_seven F) _
    (fun _ m => (edge_bounds 7 (by decide) (h.away m)).1) (a := 8) (b := 184) (by decide)
  obtain ⟨_,even⟩ := mass_even G S
  omega

variable {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}

theorem ResidualGraph.at121 (F : SevenFloors) (r : ResidualGraph lo hi X) :
    ResidualGraph 121 hi X := by
  have t := r.thin34.floor121 F (by simp)
  rw [r.mass_eq] at t
  exact ⟨r.loopless,r.edge,t,r.upper,r.cap⟩

/-- `OrientedShort34` with its lower edge bound as a parameter. -/
def OrientedShortFrom (lo : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph lo 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → Oriented X L w → layerTest 9 6 30 117 130 X L = false

theorem orientedShortFrom_120 : OrientedShortFrom 120 ↔ OrientedShort34 := Iff.rfl

theorem OrientedShortFrom.of_floors (F : SevenFloors) (t : OrientedShortFrom 121) :
    OrientedShort34 :=
  fun X r => t X (r.at121 F)

theorem PartnerTest34.of_floors (F : SevenFloors) (t : PartnerTest34 121 hi) :
    PartnerTest34 lo hi := by
  intro X r out _ L inv
  have r' := r.at121 F
  exact t X r' out (fun m => absurd r'.lower (by omega)) L inv

/-- The partner tests that remain when the floors hold. -/
structure FloorTests34 : Prop where
  floors : SevenFloors
  short : OrientedShortFrom 121
  sparse : PartnerTest34 121 130
  first : PartnerTest34 131 131
  second : PartnerTest34 132 132

theorem FloorTests34.partners (t : FloorTests34) : PartnerTests34 :=
  ⟨t.short.of_floors t.floors,t.sparse.of_floors t.floors,t.first,t.second⟩

theorem bound_from_floors {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : FloorTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_partners G hk n h t.partners

end Erdos151
