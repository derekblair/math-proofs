import MathProofs.DyadicRank.StoredWalkField
import MathProofs.DyadicRank.StoredWalkMass
import MathProofs.DyadicRank.StoredWalkReserve
import MathProofs.DyadicRank.StoredBitGraph

/-! Use the same table at every prime and index the requested sites
independently of the code. The walk count affects the trace length,
but the graph contract holds without a walk-count hypothesis. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable (s : Shape) (N : Graph s.n) (z : Pattern.Weight s.p s.n)
    {m : ℕ} (sites : Fin m → Pattern.Role s.p × Fin s.n)

def plan : Shape.Plan :=
  let t := compile s.p N (partitions s.p)
  ⟨fun q => translate q (weights z) t.code, fun _ => source t,
    fun _ k => if h : k < m then port (slot (sites ⟨k,h⟩)) else 1⟩

theorem plan_site (q : ℕ) (i : Fin m) :
    (plan s N z sites).site q i = port (slot (sites i)) := by simp [plan]

theorem plan_prefix (hp : 0 < s.p) (q : ℕ) :
    s.graphPrefix (plan s N z sites) N z sites q := by
  refine ⟨translate_legal q (weights z) (prefix_spec (p := s.p) q N _).1, ?_⟩
  intro i
  rw [plan_site]
  constructor
  · unfold plan
    rw [leaves_eq]
    exact (seed_spec q (weights z) (slot (sites i)) (port_fit (slot (sites i)))).1
  intro a ha
  obtain ⟨hl,hm⟩ := translate_source q (weights z) (slot (sites i)) N (partitions s.p) ha
  rw [mass_eq hp N a ((mem_partitions _ _).mp ha).1] at hm
  exact ⟨hl,hm⟩

theorem plan_need (q : ℕ) :
    s.need (plan s N z sites) q = need s.p N (partitions s.p) := by
  simp only [Shape.need, plan, cursor_eq, need]

theorem room_cells (he : raw N = s.e) : room s.p N (partitions s.p) ≤ s.cells := by
  have h := universal_fit s.p N (partitions s.p) (Nat.factorial_pos s.p)
    (partitions_le s.p) (H := s.height) (by unfold Shape.height; omega)
  rw [he] at h
  exact h.trans (Nat.le_add_left _ _)

theorem plan_cells (he : raw N = s.e) (q : ℕ) : s.need (plan s N z sites) q ≤ s.cells := by
  rw [plan_need]
  refine Nat.le_trans ?_ (room_cells s N he)
  unfold room
  omega

end DyadicRank.StoredWalk
