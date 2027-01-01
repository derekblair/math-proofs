import MathProofs.DyadicRank.StoredRetainedIssue

/-! Measure saved cursors without re-running the compiler. Count
stored body elements, including the extra zero in each program. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit
open StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained (budget)

def peak (ds : List Issue) := (ds.map Issue.extent).foldr max 0

namespace Input
variable {s : Shape} (x : Input s.n) {r : ℕ}

theorem issue_peak : peak (x.issues (s := s)) = x.reserve (s := s) := by
  simp only [peak,issues,List.map_map,Function.comp_def,issue_extent,reserve]

theorem issue_cost (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    let ds := x.issues (s := s)
    ds.length = s.count ∧
    (ds.map fun a => a.plan.body.length).sum ≤ s.count*(x.limit r s.p s.digits+1) ∧
    (ds.map Issue.probes).sum ≤ s.count*budget s.n x.e x.base x.w r ∧
    (ds.map Issue.names).sum ≤ s.count*x.nameBound (s := s) r := by
  dsimp only [issues]
  rw [List.length_map,s.screened_length,List.map_map,List.map_map,List.map_map]
  exact ⟨rfl,sum_bound (s := s) _ _ (fun q hq => x.issue_count q hq h hp),x.pass_cost h hp⟩

end Input
end DyadicRank.StoredRetained
