import MathProofs.Erdos151.RamseyDistantTriangle
import MathProofs.Erdos151.RamseyActive62
import MathProofs.Erdos151.RamseyActiveInputs

/-! Iterating the distant triangle argument needs no prior assumption
of a good coloring. At the last step only the two lone degrees matter. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

/-- Apply the finite order-43 result to a numbering of the actual
43-set. The ambient vertex type can live in any universe. -/
theorem ten_on_43 {V : Type*} (S : Finset V) : RamseyOn S 43 10 := by
  intro A tf U s n
  obtain ⟨f,inj,eq⟩ := numbering n
  have mem (i) : f i ∈ U := by rw [← eq]; exact mem_image_of_mem f (mem_univ i)
  let B : SimpleGraph (Fin 43) := {
    Adj i j := A.Adj (f i) (f j)
    symm := ⟨fun _ _ a => a.symm⟩
    loopless := ⟨fun _ a => a.ne rfl⟩ }
  have free : TriangleFreeOn B univ :=
    fun i j k _ _ _ => tf (s (mem i)) (s (mem j)) (s (mem k))
  obtain ⟨I,_,size,h⟩ := ramsey_ten43 univ B free univ (Subset.refl _) (by simp)
  refine ⟨I.image f,?_,by rw [card_image_of_injective _ inj,size],?_⟩
  · intro x i
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    exact mem j
  intro x y i j
  obtain ⟨a,u,rfl⟩ := mem_image.mp i
  obtain ⟨b,v,rfl⟩ := mem_image.mp j
  exact h u v

namespace ActiveCuts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V} {x y : V}

theorem low30 (hk : G.CliqueFree 4) (n : 30 ≤ R.card) (bad : ¬ FreeIn G R 9) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 := by
  refine lower_live (k := 5) (m := 24) hk ramsey_eight29 ramsey_six ?_
    (by omega) (by omega) (by decide) bad
  intro S _ fail w _
  have := degree_cap (k := 7) hk fail w
  have := live_size G S w
  omega

theorem low38 (hk : G.CliqueFree 4) (n : 38 ≤ R.card) (bad : ¬ FreeIn G R 10) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 :=
  lower_live (k := 6) (m := 30) hk ramsey_nine36 ramsey_seven23
    (fun _ => low30 hk) (by omega) (by omega) (by decide) bad

theorem low46 (hk : G.CliqueFree 4) (n : 46 ≤ R.card) (bad : ¬ FreeIn G R 11) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 :=
  lower_live (k := 7) (m := 38) hk ten_on_43 ramsey_eight29
    (fun _ => low38 hk) (by omega) (by omega) (by decide) bad

theorem double39 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 39 ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 10 :=
  double_transfer (k := 7) core hk bd u v ne no ramsey_eight29 n (low38 hk (by omega))

theorem double46 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 46 ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 11 :=
  double_transfer (k := 8) core hk bd u v ne no ramsey_nine36 n (low46 hk n)

end ActiveCuts
end Erdos151
