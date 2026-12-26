import MathProofs.ATSPCore.Adjustment

/-! Dispatch both data-dependent indices and share all registers across the next round. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def ownerCost (n B : ℕ) := (n+1)*(electionCost n 3 1 + updateCost B + 2)+1
def stepCost (n B : ℕ) := (n*n+1)*(pivotCost n B + ownerCost n B + 2)+1+4

variable [Fintype V] [Emit.Enum V]
local notation "n" => Fintype.card V

/-- The state after the update for a chosen pivot, unchanged without one. -/
noncomputable def settle (w : Hungarian.Table V) (s : State V) : Option (V × V) → State V
  | none => s
  | some (u,v) => update w s u v (holder s u v)

lemma rolls_succ (w : Hungarian.Table V) (U : Finset V) (j : ℕ) (s : State V) :
    rolls w U (j+1) s = advance w U (rolls w U j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih (advance w U s)

@[macro_inline] def ownerNet (d : Data G b w R U) (r : Ready G B s) (u v : V) :
    Writes G (ownerCost n B) B (fun x => update (w x) (s x) u v (holder (s x) u v)) := by
  intro i
  unfold ownerCost
  rw [← Fintype.card_option]
  exact dispatch_bit (fun x => holder (s x) u v)
    (fun o x => observe (update (w x) (s x) u v o) i)
    (holderBits r u v) (fun o => changeState d r u v o i)

@[macro_inline] def stepNet (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (room : k+4 ≤ B) : Writes G (stepCost n B) B (fun x => advance (w x) (U x) (s x)) := by
  have data (o : Option (V × V)) :
      Writes G (ownerCost n B) B (fun x => settle (w x) (s x) o) := by
    rcases o with _|⟨u,v⟩
    · exact fun i => (r.get i).mono (Nat.zero_le _)
    exact ownerNet d r u v
  have g : Writes G ((n*n+1)*(pivotCost n B+ownerCost n B+2)+1) B
      (fun x => settle (w x) (s x) (pivot (w x) (U x) (s x))) := by
    intro i
    rw [← Fintype.card_prod,← Fintype.card_option]
    exact dispatch_bit _ (fun o x => observe (settle (w x) (s x) o) i)
      (pivotBits d r a room) (fun o => data o i)
  intro i
  have h := mux r.active (g i) (r.get i)
  refine (h.mono (show _ ≤ stepCost n B by unfold stepCost; omega)).convert ?_
  intro x
  dsimp only [advance]
  cases pivot (w x) (U x) (s x) <;> by_cases act : (s x).active <;> simp [act,settle]

/-- Stored registers of a state together with its width bound. -/
structure Saved (G : Bank X) (w : X → Hungarian.Table V) (t B k : ℕ) (s : X → State V) where
  prog : Makes G t (regs B s)
  small : Small w s k

/-- The registers after `j` rounds, each round reading only the registers of the last. -/
@[macro_inline] def layers (d : Data G b w R U) (r : Ready G B s) (a : Small w s k) :
    (j : ℕ) → k+2*j+4 ≤ B →
    Saved G w (j*(slots n B*stepCost n B)) B (k+2*j) (fun x => rolls (w x) (U x) j (s x)) :=
  iterate (D := fun j => k+2*j+4 ≤ B →
      Saved G w (j*(slots n B*stepCost n B)) B (k+2*j) (fun x => rolls (w x) (U x) j (s x)))
    (fun _ => ⟨(Makes.read r).mono (Nat.zero_le _),a⟩)
    fun j prev room =>
      let h := prev (by omega)
      let z := (stepNet (s := fun x => rolls (w x) (U x) j (s x))
        (d.keep (H := G ∪ regs B fun x => rolls (w x) (U x) j (s x)) Into.left)
        Into.right h.small (by omega)).save
      ⟨((h.prog.chain z).recast fun _ x => by dsimp only; rw [rolls_succ]).mono (by
          have := Nat.add_mul j 1 (slots n B*stepCost n B)
          omega),by
        have g := h.small.next U
        simp only [← rolls_succ] at g
        rwa [show k+2*(j+1) = k+2*j+2 by omega]⟩

end ATSPCore.Chip
