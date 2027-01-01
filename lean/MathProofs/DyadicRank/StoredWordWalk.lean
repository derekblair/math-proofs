import MathProofs.DyadicRank.StoredWordFrame

/-! Run the packet loop on immutable lists with one local cursor per
candidate. Count the ripple increments in addition to the head tests. -/
noncomputable section
namespace DyadicRank.StoredStream
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

def walk (L : I → List (Fin n)) : ℕ → (I → ℕ) → List (Fin n × Finset I) × ℕ
  | 0, _ => ([],0)
  | k+1, z =>
    let a := pick (heads (window L z))
    match a.1 with
    | none => ([],a.2)
    | some j =>
      let f := frame j L z
      let t := walk L k f.2.1
      ((j,f.1)::t.1,a.2+f.2.2+t.2)

def increments (e : Fin n × Finset I) := e.2.card * width n

theorem walk_eq (L : I → List (Fin n)) (hl : ∀ i, (L i).length ≤ n)
    (k : ℕ) (z : I → ℕ) :
    let a := merge k (suffix L z)
    walk L k z = (a.1,a.2+(a.1.map increments).sum) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [walk,heads_window,merge]
    cases e : (pick (heads (suffix L z))).1 with
    | none => simp
    | some j =>
      obtain ⟨hu,hv,hc⟩ := frame_spec j L z hl
      simp only [ih,hu,hv,hc,List.map_cons,List.sum_cons,increments]
      exact Prod.ext rfl (by dsimp only; ring)

def indexed (L : I → List (Fin n)) := walk L (fuel L) 0

theorem indexed_eq (R : I → Finset (Fin n)) :
    let a := stream (sorted R)
    indexed (sorted R) = (a.1,a.2+(a.1.map increments).sum) := by
  have hl : ∀ i, (sorted R i).length ≤ n := by
    intro i
    simpa [sorted] using Finset.card_le_univ (R i)
  have he : suffix (sorted R) 0 = sorted R := by funext i; simp [suffix]
  unfold indexed
  rw [walk_eq _ hl,he]
  rfl

end DyadicRank.StoredStream
