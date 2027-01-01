import MathProofs.DyadicRank.MomentJointFind
import MathProofs.DyadicRank.MomentJointPin

/-! Keep the order and erase only arcs incident with the chosen
vertex. The component test is run on this punctured input. The
two output restrictions still use the original lists. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Role Rows entry)
variable {n p d : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}

def puncture (N : Input n) (u : Fin n) : Input n :=
  fun x => (N x).filter fun y => decide (x ≠ u ∧ y ≠ u)

theorem mem_puncture (N : Input n) (u x y : Fin n) :
    y ∈ puncture N u x ↔ y ∈ N x ∧ x ≠ u ∧ y ≠ u := by
  simp only [puncture,List.mem_filter,decide_eq_true_eq]

theorem fewer (N : Input n) (u : Fin n) : Arena.entries (puncture N u) ≤ Arena.entries N :=
  Finset.sum_le_sum fun _ _ => List.length_filter_le _ _

theorem symmetric (hu : Undirected N) (u : Fin n) : Undirected (puncture N u) := by
  intro x y
  rw [mem_puncture,mem_puncture]
  exact ⟨fun h => ⟨(hu x y).mp h.1,h.2.2,h.2.1⟩,fun h => ⟨(hu y x).mp h.1,h.2.2,h.2.1⟩⟩

theorem puncture_closed :
    MomentIsland.Closed (puncture N u) f ↔ Closed N u f := by
  constructor
  · exact fun h x y hy hx hz => h x y ((mem_puncture _ _ _ _).mpr ⟨hy,hx,hz⟩)
  · intro h x y hy
    obtain ⟨hm,hx,hz⟩ := (mem_puncture _ _ _ _).mp hy
    exact h x y hm hx hz

def colour (N : Input n) (u : Fin n) (d : ℕ) := MomentDensity.side (puncture N u) d

theorem colour_closed (N : Input n) (u : Fin n) (d : ℕ) : Closed N u (colour N u d) :=
  puncture_closed.mp (MomentDensity.closed _ _)

def propose (N : Input n) (d : ℕ) :=
  (findHub N).map fun u => (u,colour N u d)

theorem valid_choice (h : propose N d = some (u,f)) : Closed N u f := by
  cases he : findHub N with
  | none => simp [propose,he] at h
  | some v =>
    rw [propose,he,Option.map_some] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact colour_closed N _ d

theorem proposed_pins (h : propose N d = some (u,f)) (hp : 2 ≤ p)
    (w : Rows n p) (i : Role p) (x : Fin n) :
    entry (part N u f false) w i x + entry (part N u f true) w i x = entry N w i x :=
  entry_eq (valid_choice h) hp w i x

end DyadicRank.MomentJoint
