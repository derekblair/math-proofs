import MathProofs.ATSPCore.Adjustment

/-! Dispatch both data-dependent indices and share all registers across the next round. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def ownerCost (n B : ℕ) := (n+1)*(electionCost n 3 1 + updateCost B + 2)+1
def stepCost (n B : ℕ) := (n*n+1)*(pivotCost n B + ownerCost n B + 2)+1+4

variable [Fintype V]
local notation "n" => Fintype.card V

lemma ownerNet (d : Data G b w R U) (r : Ready G B s) (u v : V) :
    Writes G (ownerCost n B) B (fun x => update (w x) (s x) u v (holder (s x) u v)) := by
  intro i
  unfold ownerCost
  rw [← Fintype.card_option]
  exact dispatch_bit (fun x => holder (s x) u v)
    (fun o x => observe (update (w x) (s x) u v o) i)
    (holderBits r u v) (fun o => changeState d r u v o i)

lemma stepNet (d : Data G b w R U) (r : Ready G B s) (a : Small w s k) (room : k+4 ≤ B) :
    Writes G (stepCost n B) B (fun x => advance (w x) (U x) (s x)) := by
  let f : Option (V × V) → X → State V
    | none => s
    | some (u,v) => fun x => update (w x) (s x) u v (holder (s x) u v)
  have data (o) : Writes G (ownerCost n B) B (f o) := by
    rcases o with _|⟨u,v⟩
    · exact fun i => (r.get i).mono (Nat.zero_le _)
    exact ownerNet d r u v
  have g : Writes G ((n*n+1)*(pivotCost n B+ownerCost n B+2)+1) B
      (fun x => f (pivot (w x) (U x) (s x)) x) := by
    intro i
    rw [← Fintype.card_prod,← Fintype.card_option]
    exact dispatch_bit _ (fun o x => observe (f o x) i) (pivotBits d r a room) (fun o => data o i)
  intro i
  have h := mux r.active (g i) (r.get i)
  refine (h.mono (show _ ≤ stepCost n B by unfold stepCost; omega)).convert ?_
  intro x
  dsimp only [advance]
  cases pivot (w x) (U x) (s x) <;> by_cases act : (s x).active <;> simp [act,f]

def Saved (G : Bank X) (w : X → Hungarian.Table V) (t B k : ℕ) (s : X → State V) :=
  Makes G t (regs B s) ∧ Small w s k

theorem layers (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (j : ℕ) (room : k+2*j+4 ≤ B) :
    Saved G w (j*(slots n B*stepCost n B)) B (k+2*j)
      (fun x => rolls (w x) (U x) j (s x)) := by
  induction j generalizing G k s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,rolls]
    exact ⟨⟨_,le_rfl,_,.start,r⟩,a⟩
  | succ j ih =>
    have z := (stepNet d r a (by omega)).save
    have h := ih (d.keep (H := G ∪ _) Set.subset_union_left)
      (show Ready _ B _ from Set.subset_union_right) (a.next U) (by omega)
    rw [Nat.succ_mul,Nat.add_comm (j*_),show k+2*(j+1) = k+2+2*j by omega]
    exact ⟨z.both.trans h.1,h.2⟩

end ATSPCore.Chip
