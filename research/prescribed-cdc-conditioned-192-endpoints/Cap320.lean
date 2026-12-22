import Std
namespace Cap320

def periods : List Nat := [1,2,4,8,16,32,64]

theorem each_at_most_320
    (h x y n : Nat)
    (hh : h ∈ periods)
    (hn : n ≤ h*x) (hy : 193 ≤ h*y) (hxy : h*x+h*y ≤ 512+h) :
    n ≤ 320 := by
  simp only [periods,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with H|H|H|H|H|H|H <;> subst h <;> omega

#print axioms each_at_most_320
end Cap320
