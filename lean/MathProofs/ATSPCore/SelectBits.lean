import MathProofs.ATSPCore.Binary

/-! One exact-size selection step with the remaining supply and demand
in unary. The two flags decide leaf, rejection or recursion. A singleton
pivot produces the inclusion mask. The supply cursor is maintained by the caller. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

namespace Pick
variable [Fintype V]
local notation "N₀" => Fintype.card V

structure Node (V : Type) [Fintype V] where
  used : Finset V
  pivot : Finset V
  demand : ℕ
  supply : ℕ
  valid : demand ≤ Fintype.card V

abbrev Port (V : Type) [Fintype V] :=
  (V ⊕ V) ⊕ (Fin (Fintype.card V+1) ⊕ Fin (Fintype.card V))

abbrev Out (V : Type) [Fintype V] := Bool ⊕ (V ⊕ Fin (Fintype.card V))

def send (x : Node V) : Port V → Bool :=
  Sum.elim (Sum.elim (vector x.used) (vector x.pivot))
    (Sum.elim (prefixBits _ x.demand) (prefixBits _ x.supply))

def result (x : Node V) : Out V → Prop
  | .inl false => x.demand = 0
  | .inl true => x.demand ≤ x.supply
  | .inr (.inl i) => i ∈ x.used ∪ x.pivot
  | .inr (.inr i) => i.val < x.demand-1

local notation "G" => given (send (V := V))

lemma want (i : Fin (N₀+1)) : Has G 0 (fun x => i.val < x.demand) :=
  Has.input ⟨.inr (.inl i),by ext; simp [send,prefixBits]⟩

lemma possible : Has G (N₀*3+2) (fun x => x.demand ≤ x.supply) := by
  have left (i : Fin N₀) : Has G 0 (fun x => i.val < x.supply) :=
    Has.input ⟨.inr (.inr i),by ext; simp [send,prefixBits]⟩
  have h := every _ fun i : Fin N₀ =>
    (want (V := V) i.castSucc).bin (left i) (fun p q => p → q)
  rw [Fintype.card_fin] at h
  apply h.convert
  intro x
  simp only [Fin.val_castSucc]
  have := x.valid
  constructor
  · intro a
    by_contra! ne
    exact (Nat.lt_irrefl _) (a ⟨x.supply,by omega⟩ ne)
  intro le i g
  omega

lemma grow (i : V) : Has G 1 (fun x => i ∈ x.used ∪ x.pivot) := by
  have u : Has G 0 (fun x => i ∈ x.used) := Has.input ⟨.inl (.inl i),by ext; simp [send,vector]⟩
  have v : Has G 0 (fun x => i ∈ x.pivot) := Has.input ⟨.inl (.inr i),by ext; simp [send,vector]⟩
  exact (u.bin v Or).convert (by simp)

lemma decrease (i : Fin N₀) : Has G 0 (fun x => i.val < x.demand-1) :=
  (want (V := V) i.succ).convert (by intro x; simp; omega)

theorem one_step (V : Type) [Fintype V] :
    ∃ c : Net (Port V) (Out V), ∀ x : Node V,
      let r := fire c (send x)
      (∀ o, r.value o = true ↔ result x o) ∧
      r.ticks ≤ maskFee (Fintype.card V) ∧ r.peak ≤ maskFee (Fintype.card V) := by
  have zero := (want (V := V) 0).neg
  have both := Makes.pair zero (possible (V := V))
  have outputs := both.pair ((make _ (grow (V := V))).pair (make _ (decrease (V := V))))
  obtain ⟨c,t,e⟩ := compile (send (V := V)) result (outputs.out (by
    rintro _ ⟨(i|i),rfl⟩
    · cases i
      · exact Or.inl (Or.inl (by ext; simp [result]))
      exact Or.inl (Or.inr rfl)
    cases i with
    | inl v => exact Or.inr (Or.inl ⟨v,rfl⟩)
    | inr j => exact Or.inr (Or.inr ⟨j,rfl⟩)))
  refine ⟨c,fun x => ?_⟩
  dsimp only
  rw [fire_exact]
  simp only [Out,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,maskFee] at t ⊢
  exact ⟨e x,by omega,by omega⟩

end Pick

end ATSPCore.Meter
