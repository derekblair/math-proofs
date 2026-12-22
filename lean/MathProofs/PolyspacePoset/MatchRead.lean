import MathProofs.PolyspacePoset.MatchLevels

/-! Read the three tables past any number of more recent
records. The first matching is oriented using the original
strict comparisons before any higher link test. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

variable {X : Type} {W : Scope X} {s : X → Sample}

def UnitRows (W : Scope X) (s : X → Sample) :=
  Span W (fun x => (units (points (s x))).map (oneKey (s x)).code)
def GroupRows (W : Scope X) (s : X → Sample) :=
  Span W (fun x => (groups (points (s x))).map (twoKey (s x)).code)
def BundleRows (W : Scope X) (s : X → Sample) :=
  Span W (fun x => (bundles (points (s x))).map (threeKey (s x)).code)

theorem read_units (m : Makes W (fun x => (s x).n)) (h : AtField W (fun x => firstTape (s x))) :
    UnitRows W s ∧ Edges W (fun x => adjacentKey (s x)) := by
  unfold firstTape passTape ledger at h
  obtain ⟨a,b⟩ := read_complete m h (by
    intro x
    rw [List.length_map]
    exact (partition_size _ _).trans (points_size _).le) (by
    intro x i hi
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact (oneKey _).pos z)
  have l : Edges W (fun x => lessKey (s x)) := less_source m b
  refine ⟨(a.map (f := fun x => orderedKey (s x)) (ordered_source l)).eq ?_,adjacent_source l⟩
  intro x
  simp [units,Function.comp_def,ordered_key,oneKey]

theorem read_groups (m : Makes W (fun x => (s x).n))
    (h : AtField W (fun x => secondTape (s x))) :
    GroupRows W s ∧ AtField W (fun x => firstTape (s x)) := by
  unfold secondTape passTape ledger at h
  apply read_complete m h
  · intro x
    rw [List.length_map]
    exact group_size _
  · intro x i hi
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact (twoKey _).pos z

theorem read_bundles (m : Makes W (fun x => (s x).n))
    (h : AtField W (fun x => thirdTape (s x))) :
    BundleRows W s ∧ AtField W (fun x => secondTape (s x)) := by
  unfold thirdTape passTape ledger at h
  apply read_complete m h
  · intro x
    rw [List.length_map]
    exact bundle_size _
  · intro x i hi
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact (threeKey _).pos z

end PolyspacePoset.Store.Physical.Builder
