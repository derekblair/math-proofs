import MathProofs.Erdos151.RamseyOrbit
import MathProofs.Erdos151.RamseyTwoExtra
import MathProofs.Erdos151.RamseyThreeExtra
import MathProofs.Erdos151.RamseyHeavy
import MathProofs.Erdos151.RamseyDeep

/-! Coverage for two and three extra edges. These checks range over
all sublists of the appropriate length, including the degree violations. -/
namespace Erdos151

def previous34 := (additions34.map Prod.fst) ++ (fiveRows34.map Prod.fst)

theorem previous34_good : ∀ G ∈ previous34, Excluded34 G := by
  intro G h X p copy L
  rcases List.mem_append.mp h with m|m
  · obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    exact reject_more34 ⟨_,List.mem_map_of_mem (f := fun c => (moreEdges34 c.1,c.2)) u,p,copy⟩
  · obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    exact reject_five34 ⟨_,List.mem_map_of_mem (f := fun c => (moreEdges34 c.1,c.2)) u,p,copy⟩

def twoExtra34 : List (List (Fin 34 × Fin 34)) :=
  [[(1,7),(11,16)],
   [(1,7),(2,18)],
   [(1,7),(13,19)],
   [(11,16),(2,18)]] ++ previous34

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem twoExtra34_cover : coversExtras twoExtra34 2 = true := by
  decide +kernel

theorem twoExtra34_good :
    ∀ G ∈ twoExtra34, Excluded34 G := by
  intro G h
  rcases List.mem_append.mp h with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact excludeBranch8
    · exact excludeBranch9
    · exact excludeBranch10
    · exact excludeBranch13
  · exact previous34_good _ m

def threeExtra34 : List (List (Fin 34 × Fin 34)) :=
  [[(1,4),(11,16),(2,18)],
   [(1,4),(11,16),(5,18)],
   [(1,4),(11,16),(2,21)],
   [(1,4),(11,16),(5,21)],
   [(1,4),(11,16),(7,23)],
   [(1,4),(13,16),(5,18)],
   [(1,4),(13,16),(2,21)],
   [(1,4),(13,16),(5,21)],
   [(1,4),(2,18),(13,19)],
   [(1,4),(2,18),(7,23)],
   [(1,4),(11,19),(5,21)],
   [(1,4),(13,19),(5,21)],
   [(1,4),(13,19),(7,23)],
   [(1,4),(5,21),(7,23)],
   [(1,7),(11,16),(2,18)],
   [(1,7),(11,16),(13,19)],
   [(1,7),(11,16),(5,21)],
   [(1,7),(11,16),(4,23)],
   [(1,7),(11,16),(15,25)],
   [(1,7),(2,18),(5,21)],
   [(1,7),(2,18),(4,23)],
   [(1,7),(2,18),(15,25)],
   [(1,7),(13,19),(5,21)],
   [(1,7),(13,19),(15,25)],
   [(11,16),(2,18),(15,25)],
   [(11,16),(2,18),(4,23)]] ++ previous34

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem threeExtra34_cover : coversExtras threeExtra34 3 = true := by
  decide +kernel

theorem threeExtra34_good (last : Excluded34 [(11,16),(2,18),(4,23)]) :
    ∀ G ∈ threeExtra34, Excluded34 G := by
  intro G h
  rcases List.mem_append.mp h with m|m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact excludeBranch15
    · exact excludeBranch16
    · exact excludeBranch18
    · exact excludeBranch19
    · exact excludeBranch20
    · exact excludeBranch22
    · exact excludeBranch24
    · exact excludeBranch25
    · exact excludeBranch28
    · exact excludeBranch30
    · exact excludeBranch32
    · exact excludeBranch34
    · exact excludeBranch35
    · exact excludeBranch37
    · exact excludeBranch40
    · exact excludeBranch41
    · exact excludeBranch42
    · exact excludeBranch43
    · exact excludeBranch44
    · exact excludeBranch45
    · exact excludeBranch46
    · exact excludeBranch47
    · exact excludeBranch48
    · exact excludeBranch49
    · exact excludeBranch52
    · exact last
  · exact previous34_good _ m

end Erdos151
