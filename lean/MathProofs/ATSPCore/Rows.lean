import MathProofs.ATSPCore.Rounds

/-! Run every padded row and retain the old state if the row is absent or a previous row failed. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def blockCost (n B : ℕ) :=
  (slots n B*2 + (n+1)*(slots n B*stepCost n B)) + slots n B*8

def stateCost (n B : ℕ) := slots n B*1+n*blockCost n B
def width (n b : ℕ) := b+n*(2*(n+1))+4

variable [Fintype V]
local notation "n" => Fintype.card V

lemma rowNet (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (room : k+2*(n+1)+4 ≤ B) (u : V) :
    Saved G w (blockCost n B) B (k+2*(n+1)) (fun x => block (w x) (R x) (U x) u (s x)) := by
  let z := fun x => beginRow u (s x)
  let out := fun x => rolls (w x) (U x) (n+1) (z x)
  have load := (reset r u).save
  have c := layers (s := z) (d.keep (H := G ∪ regs B z) Set.subset_union_left)
    Set.subset_union_right a (n+1) room
  have g := load.both.trans c.1
  have restored : Ready (G ∪ regs B out) B out := Set.subset_union_right
  have old : Ready (G ∪ regs B out) B s := Set.Subset.trans r Set.subset_union_left
  have test := (Has.input (d.row u)).bin r.active.neg And
  have yes : Writes _ 0 B out := restored.get
  have no : Writes _ 0 B s := old.get
  have save := (yes.select no (test.weaken Set.subset_union_left)).save
  have eq : (fun x => if u ∈ R x ∧ ¬ (s x).active then out x else s x) =
      (fun x => block (w x) (R x) (U x) u (s x)) := rfl
  refine ⟨g.both.trans ?_,?_⟩
  · rw [← eq]
    convert save using 2
    funext x; split_ifs <;> rfl
  intro x
  dsimp only [block]
  split
  · exact c.2 x
  exact a.mono (Nat.le_add_right ..) x

theorem processNet (d : Data G b w R U)
    (price : ∀ x, Hungarian.Priced univ univ (w x) (2^b))
    (l : List V) (room : b+l.length*(2*(n+1))+4 ≤ B) :
    Saved G w (slots n B*1+l.length*blockCost n B) B (b+l.length*(2*(n+1)))
      (fun x => process (w x) (R x) (U x) b l) := by
  induction l with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    have start : Writes G 1 B (fun _ => boot V b) := fun i => Has.lit _ _
    refine ⟨start.save,fun x => ⟨price x,?_,?_⟩⟩
    · intro v _
      simp [process,boot]
    intro v _
    simp [process,boot]
  | cons u l ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc] at room
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc b]
    have a := ih (by omega)
    have g := rowNet (d.keep (H := G ∪ _) Set.subset_union_left)
      Set.subset_union_right a.2 room u
    exact ⟨a.1.both.trans g.1,g.2⟩

theorem finalNet (d : Data G b w R U)
    (price : ∀ x, Hungarian.Priced univ univ (w x) (2^b)) :
    Makes G (stateCost n (width n b))
      (regs (width n b) (fun x => finalState (w x) (R x) (U x) b)) := by
  have g := (processNet (B := width n b) d price univ.toList (by simp [width])).1
  simpa only [length_toList,card_univ,stateCost,finalState] using g

end ATSPCore.Chip
