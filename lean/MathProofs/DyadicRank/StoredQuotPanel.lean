import MathProofs.DyadicRank.StoredQuotNames

/-! The first hop keeps all middle vertices. Only the endpoints
are restricted to representatives. The incoming panel is used to
size the expansion before making any of its records. -/
namespace DyadicRank.StoredQuot
open Finset
open Route (Input Panel panel)
open Sieve.Pinned (sources)
open Sieve.Pinned.Discovery (keys)
variable {n : ℕ}

def reps (f : Fin n → Fin n) := (List.finRange n).filter fun i => decide (f i = i)

theorem reps_spec (f : Fin n → Fin n) :
    (reps f).Nodup ∧ ∀ i, i ∈ (reps f).toFinset ↔ f i = i := by
  exact ⟨(List.nodup_finRange n).filter _,fun i => by simp [reps]⟩

def restrict (N : Input n) (f : Fin n → Fin n) :=
  panel N (List.finRange n) (reps f)

theorem restrict_spec (N : Input n) (f : Fin n → Fin n) (i : Fin n) :
    let l := keys (restrict N f).1 i
    l.Nodup ∧ l.toFinset = (N i).toFinset ∩ (reps f).toFinset := by
  obtain ⟨hg,he⟩ := Route.panel_spec N (List.finRange n) (reps f) i (List.mem_finRange i)
  exact ⟨hg.1,he⟩

theorem restrict_length (N : Input n) (f : Fin n → Fin n) (i : Fin n) :
    (keys (restrict N f).1 i).length = ((N i).toFinset ∩ (reps f).toFinset).card := by
  obtain ⟨hd,he⟩ := restrict_spec N f i
  rw [← List.toFinset_card_of_nodup hd,he]

theorem turn_set (N : Input n) (i : Fin n) : (turn N i).toFinset = sources N i := by
  change ((MomentTwin.transpose N).1 i).toFinset = _
  ext x
  simp [sources,MomentTwin.mem_transpose]

def measure (b c : Panel n) :=
  ((List.finRange n).map fun i => (keys b i).length * (keys c i).length).sum

def count (N : Input n) (C : MomentTwin.Maps n) :=
  measure (restrict (turn N) C.left).1 (restrict N C.right).1

end DyadicRank.StoredQuot
