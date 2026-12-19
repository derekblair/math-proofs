import MathProofs.ATSPCore.Binary

/-! One exact-size selection step with the remaining supply and demand
in unary. The two flags decide leaf, rejection or recursion. A singleton
pivot produces the inclusion mask. The supply cursor is maintained by the caller. -/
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

noncomputable def send (x : Node V) : Port V → Bool :=
  Sum.elim (Sum.elim (vector x.used) (vector x.pivot))
    (Sum.elim (prefixBits _ x.demand) (prefixBits _ x.supply))

def result (x : Node V) : Out V → Prop
  | .inl false => x.demand = 0
  | .inl true => x.demand ≤ x.supply
  | .inr (.inl i) => i ∈ x.used ∪ x.pivot
  | .inr (.inr i) => i.val < x.demand-1

local notation "G" => given (send (V := V))

def want (i : Fin (N₀+1)) : Has G 0 (fun x => i.val < x.demand) :=
  Has.input ⟨.inr (.inl i),by ext; simp [send,prefixBits]⟩

def possible : Has G (N₀*3+2) (fun x => x.demand ≤ x.supply) :=
  let left (i : Fin N₀) : Has G 0 (fun x => i.val < x.supply) :=
    Has.input ⟨.inr (.inr i),by ext; simp [send,prefixBits]⟩
  ((every _ fun i : Fin N₀ => (want (V := V) i.castSucc).bin (left i) (fun p q => p → q)).convert
    fun x => by
      simp only [Fin.val_castSucc]
      have := x.valid
      constructor
      · intro a
        by_contra! ne
        exact (Nat.lt_irrefl _) (a ⟨x.supply,by omega⟩ ne)
      intro le i g
      omega).mono (by rw [Fintype.card_fin])

def grow (i : V) : Has G 1 (fun x => i ∈ x.used ∪ x.pivot) :=
  let u : Has G 0 (fun x => i ∈ x.used) :=
    Has.input ⟨.inl (.inl i),by ext; simp [send,vector]⟩
  let v : Has G 0 (fun x => i ∈ x.pivot) :=
    Has.input ⟨.inl (.inr i),by ext; simp [send,vector]⟩
  (u.bin v Or).convert (by simp)

def decrease (i : Fin N₀) : Has G 0 (fun x => i.val < x.demand-1) :=
  (want (V := V) i.succ).convert (by intro x; simp; omega)

/-- The selection step for the label order of `Enum`. -/
def stepProgram (V : Type) [Fintype V] [Emit.Enum V] [DecidableEq V] :
    Makes (given (send (V := V))) (4*Fintype.card V+3) (Bank.of fun o x => result x o) :=
  (((((want 0).neg.convert fun x => by simp).pair possible).pair
    ((make _ grow).pair (make _ decrease))).out fun _ ⟨o,e⟩ => match o, e with
    | .inl false, e => ⟨.inl (.inl ()),e⟩
    | .inl true, e => ⟨.inl (.inr ()),e⟩
    | .inr (.inl v), e => ⟨.inr (.inl v),e⟩
    | .inr (.inr j), e => ⟨.inr (.inr j),e⟩).mono (by simp only [Fintype.card_fin]; omega)

theorem one_step (V : Type) [Fintype V] :
    ∃ c : Net (Port V) (Out V), ∀ x : Node V,
      let r := fire c (send x)
      (∀ o, r.value o = true ↔ result x o) ∧
      r.ticks ≤ maskFee (Fintype.card V) ∧ r.peak ≤ maskFee (Fintype.card V) := by
  let _ : Emit.Enum V := ⟨Emit.Order.all V⟩
  classical
  let p := stepProgram V
  refine ⟨p.net,fun x => ?_⟩
  dsimp only
  rw [fire_exact]
  have t := p.size
  simp only [Out,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,maskFee] at t ⊢
  exact ⟨p.compiled x,by omega,by omega⟩

end Pick

end ATSPCore.Meter
