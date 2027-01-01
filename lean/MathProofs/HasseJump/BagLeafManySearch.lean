import MathProofs.HasseJump.BagLeafManyGuide

/-! # Reading one witness across all levels and degrees

The recursion uses one supplied target per incident edge and the
first matching local move. At the top it returns a decomposition of
the whole graph whenever a compatible finite certificate exists.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n}
  {z : GuideTree n} {t : Target n}

def read (sym : ∀ i j, G i j = G j i) : {U S : Area n} →
    (d : Network G k U S) → (t : Target n) → t ∈ records d →
      {z // Whole G U k z ∧ Realizes U S k t z}
  | _, _, .node a p out sep kids, t, hit => by
    let c : Scan _ n := ⟨a,G,k,p⟩
    let choice := pickMove c out (fun i => records (kids i)) t hit
    let child := fun i => read sym (kids i) (choice.1.1 i) (choice.2.1 i)
    let answer := together (c := c) (g := fun i => (child i).1) sym sep choice.2.2.1
      (fun i => (child i).2.1) (fun i => (child i).2.2)
    refine ⟨answer.1,answer.2.1,?_⟩
    exact Eq.mp (congrArg (fun r => Realizes a.total a.out k r answer.1) choice.2.2.2)
      answer.2.2.realizes

def search (sym : ∀ i j, G i j = G j i) (d : Network G k U S) : Option (GuideTree n) :=
  if h : records d ≠ [] then some (read sym d _ (List.head_mem h)).1 else none

theorem search_iff (sym : ∀ i j, G i j = G j i) (d : Network G k U S) :
    (search sym d).isSome = true ↔ ∃ t, Certificate d t := by
  unfold search
  split
  · rename_i h
    exact iff_of_true rfl ⟨_,(records_iff d).mp (List.head_mem h)⟩
  rename_i no
  exact iff_of_false (by simp) (fun ⟨_,h⟩ => no (List.ne_nil_of_mem ((records_iff d).mpr h)))

theorem search_sound (sym : ∀ i j, G i j = G j i) (d : Network G k U S)
    (hit : search sym d = some z) :
    Whole G U k z ∧ ∃ t, Certificate d t ∧ Realizes U S k t z := by
  unfold search at hit
  split at hit
  · rename_i h
    have ok := (read sym d _ (List.head_mem h)).2
    rw [Option.some.inj hit] at ok
    exact ⟨ok.1,_,(records_iff d).mp (List.head_mem h),ok.2⟩
  contradiction

theorem width (sym : ∀ i j, G i j = G j i) (d : Network G k univ S)
    (hit : Certificate d t) : TreewidthLE (fun i j => G i j = true) k := by
  have h := (read sym d t ((records_iff d).mpr hit)).2.1
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
    (fun _ _ e => e) h.linked h.names h.cover h.small
  exact ⟨T⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
