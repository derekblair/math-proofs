import Std
namespace Cap404

def quotas : List (Nat × Nat) := [(1,10),(2,9),(4,8),(8,7),(16,6),(32,5),(64,4)]

theorem cap_404
    (h q x y n : Nat)
    (hq : (h,q) ∈ quotas)
    (hn : n ≤ h*x) (hy : 32 ≤ h*y) (hry : q ≤ y)
    (hw : h*x+h*y ≤ 432+h) : n ≤ 404 := by
  simp only [quotas,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hq
  rcases hq with G|G|G|G|G|G|G <;>
    obtain ⟨rfl,rfl⟩ := G <;> omega

#print axioms cap_404
end Cap404
