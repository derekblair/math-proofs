import MathProofs.ATSPCore.Rounds

/-! Run every padded row and retain the old state if the row is absent or a previous row failed. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def blockCost (n B : ℕ) :=
  (slots n B*2 + (n+1)*(slots n B*stepCost n B)) + slots n B*8

def stateCost (n B : ℕ) := slots n B*1+n*blockCost n B
def width (n b : ℕ) := b+n*(2*(n+1))+4

/-- Registers of pointwise equal states share their names. -/
@[macro_inline] def regsOf {z : X → State V} (e : ∀ x, s x = z x) :
    Into (regs B z) (regs B s) :=
  Into.of fun _ x => by rw [e x]

/-- The registers of the initial state are constants. -/
instance (i : Slot V B) : Decidable (observe (boot V b) i) := by
  rcases i with _|⟨v|v|v|v|⟨v,j⟩|⟨v,i,j⟩|⟨v,i⟩|⟨v,i⟩⟩ <;> dsimp only [observe,boot] <;>
    infer_instance

variable [Fintype V] [Emit.Enum V]
local notation "n" => Fintype.card V

@[macro_inline] def rowNet (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (room : k+2*(n+1)+4 ≤ B) (u : V) :
    Saved G w (blockCost n B) B (k+2*(n+1)) (fun x => block (w x) (R x) (U x) u (s x)) :=
  let load := (reset r u).save
  let c := layers (s := fun x => beginRow u (s x))
    (d.keep (H := G ∪ regs B fun x => beginRow u (s x)) Into.left) Into.right a (n+1) room
  let g := load.both.trans c.prog
  let restored : Ready (G ∪ regs B fun x => rolls (w x) (U x) (n+1) (beginRow u (s x))) B
    (fun x => rolls (w x) (U x) (n+1) (beginRow u (s x))) := Into.right
  let old : Ready (G ∪ regs B fun x => rolls (w x) (U x) (n+1) (beginRow u (s x))) B s :=
    r.trans Into.left
  let test := (Has.input (d.row u)).bin r.active.neg And
  let yes : Writes _ 0 B fun x => rolls (w x) (U x) (n+1) (beginRow u (s x)) := restored.get
  let no : Writes _ 0 B s := old.get
  let save := (yes.select no (test.weaken Into.left)).save
  ⟨g.both.trans (save.out (regsOf fun x => by dsimp only [block]; split_ifs <;> rfl)),by
    intro x
    dsimp only [block]
    split
    · exact c.small x
    exact a.mono (Nat.le_add_right ..) x⟩

/-- The registers after the listed rows, the last entry first. -/
@[macro_inline] def processNet (d : Data G b w R U)
    (price : ∀ x, Hungarian.Priced univ univ (w x) (2^b)) (l : List V) :
    b+l.length*(2*(n+1))+4 ≤ B →
    Saved G w (slots n B*1+l.length*blockCost n B) B (b+l.length*(2*(n+1)))
      (fun x => process (w x) (R x) (U x) b l) :=
  foldList (D := fun l => b+l.length*(2*(n+1))+4 ≤ B →
      Saved G w (slots n B*1+l.length*blockCost n B) B (b+l.length*(2*(n+1)))
        (fun x => process (w x) (R x) (U x) b l))
    (fun _ =>
      let start : Writes G 1 B (fun _ => boot V b) := fun i => Has.lit G (observe (boot V b) i)
      ⟨start.save.mono (by simp),by
        intro x
        simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
        exact ⟨price x,by intro v _; simp [process,boot],by intro v _; simp [process,boot]⟩⟩)
    (fun u l prev room =>
      have e := Nat.add_mul l.length 1 (2*(n+1))
      let a := prev (by rw [List.length_cons] at room; omega)
      let g := rowNet (s := fun x => process (w x) (R x) (U x) b l)
        (d.keep (H := G ∪ regs B fun x => process (w x) (R x) (U x) b l) Into.left)
        Into.right a.small (by rw [List.length_cons] at room; omega) u
      ⟨(a.prog.both.trans g.prog).mono (by
        rw [List.length_cons]
        have := Nat.add_mul l.length 1 (blockCost n B)
        omega),(show b+l.length*(2*(n+1))+2*(n+1) = b+(u::l).length*(2*(n+1)) by
          rw [List.length_cons]
          omega) ▸ g.small⟩)
    l

@[macro_inline] def finalNet (d : Data G b w R U)
    (price : ∀ x, Hungarian.Priced univ univ (w x) (2^b)) :
    Makes G (stateCost n (width n b))
      (regs (width n b) (fun x => finalState (w x) (R x) (U x) b)) :=
  (processNet (B := width n b) d price (Emit.Enum.items V)
    (by rw [Emit.Enum.count]; simp [width])).prog.mono (by simp [stateCost,Emit.Enum.count])

end ATSPCore.Chip
