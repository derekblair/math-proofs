import Std
namespace ScalarSlice

def L : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

def R : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | _ => 2

def arms : List (Nat × Nat) := [(3,2),(2,3)]

def modes : List (Nat × (Nat × Nat)) :=
  arms.flatMap fun a => arms.flatMap fun b =>
   [(L a.1 ^^^ R b.1,(L a.2,R b.2)),
    (R a.1 ^^^ L b.1,(R a.2,L b.2))]

def fibre (c : Nat) : List (Nat×Nat) :=
  ((modes.filter (fun e => e.1 == c)).map Prod.snd).eraseDups

theorem fibre_modes :
    (List.range 4).map fibre = [[(3,2),(2,3)],[(1,1)],[(1,2),(2,1)],[(1,3),(3,1)]] := by decide

def quotas : List (Nat × Nat) := [(1,10),(2,9),(4,8),(8,7),(16,6),(32,5),(64,4)]

private theorem bound
    (h q x y a limit : Nat)
    (hq : (h,q) ∈ quotas)
    (hl : limit=512 ∨ limit=452 ∨ limit=440 ∨ limit=438)
    (ha : a ≤ h*x) (hy : 32 ≤ h*y) (hyq : q ≤ y)
    (hc : h*x+h*y ≤ limit+h) :
    a ≤ (if limit=512 then 484 else if limit=452 then 424 else if limit=440 then 412 else 408) := by
  simp only [quotas,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hq
  rcases hq with hq|hq|hq|hq|hq|hq|hq <;> obtain ⟨rfl,rfl⟩ := hq <;>
    rcases hl with rfl|rfl|rfl|rfl <;> simp <;> omega

theorem both_wide_cap
    (h q x y a : Nat)
    (hq : (h,q) ∈ quotas)
    (ha : a ≤ h*x) (hy : 129 ≤ h*y) (hyq : q ≤ y)
    (hc : h*x+h*y ≤ 512+h) : a ≤ 384 := by
  simp only [quotas,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hq
  rcases hq with hq|hq|hq|hq|hq|hq|hq <;> obtain ⟨rfl,rfl⟩ := hq <;> omega

#print axioms fibre_modes
#print axioms bound
#print axioms both_wide_cap
end ScalarSlice
