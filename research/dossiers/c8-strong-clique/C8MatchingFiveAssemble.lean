import C8MatchingFivePointwise
import C8MatchingFiveAtlas
import C8MaximumMatchingCount

namespace C8Skeleton
open C8MaxMatching
open Ports
open Finset

def ExceptionFive {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (Δ : Nat) : Prop :=
  ∀ j ∈ pointwiseExceptions5, ∀ c : Fin 10 ↪ V,
    (∀ i k : Fin 10, adj supportBank5[j]! i.val k.val = true ↔ G.Adj (c i) (c k)) →
    (∀ q : Fin 5, H.Adj (c (pairEnd q false)) (c (pairEnd q true))) →
    (∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) →
    6 ≤ Δ → Δ ≤ 17 →
    (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ-21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23)

theorem matching_five_supported_bounds_of_exceptions {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (spoke : Nat → V) (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ j, j < 10 ∧ x = spoke j) ∨ (∃ j, j < 10 ∧ y = spoke j))
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ) (remaining : ExceptionFive G H Δ)
    (hi : Δ ≤ 17) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7 * Δ - 21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support5 G H spoke inj spokeH sub strong free
  have pairH (q : Fin 5) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
    simpa [pairEnd, Bool.toNat] using pr q
  have cv : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c := by
    intro x y h
    rcases cover h with hx | hy
    · exact Or.inl ((range x).2 hx)
    · exact Or.inr ((range y).2 hy)
  rcases point5_census j hj with exc | ⟨d,valid,eq⟩
  · by_cases lo : 6 ≤ Δ
    · exact remaining j exc c amb pairH cv lo hi
    · exact ⟨fun h => (lo (by omega)).elim, fun h => (lo (by omega)).elim⟩
  · have same : ∀ i k : Fin 10, adj d.g i.val k.val = true ↔ G.Adj (c i) (c k) := by
      simpa only [eq] using amb
    exact Pointwise.bounds G H d valid c same pairH cv sub strong free Δ cap

#print axioms matching_five_supported_bounds_of_exceptions

theorem matching_five_bounds_of_exceptions {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 5 → Bool → V)
    (injective : Function.Injective (fun p : Fin 5 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 5)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (remaining : ExceptionFive G H Δ) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7 * Δ - 21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  by_cases high : 18 ≤ Δ
  · have h := edge_count_of_maximum G H 5 Δ e sub cap injective edges maximum
    have hC : (5 : Nat).choose 2 = 10 := by decide +kernel
    rw [hC] at h
    exact ⟨fun _ => by omega, fun h6 => by omega⟩
  let pair (i : Nat) : Fin 5 × Bool :=
    (⟨(i/2)%5,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := e (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 10 := by
    intro i j hi hj h
    have he : pair i = pair j := injective h
    have p := congrArg (fun x : Fin 5 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%5 = (j/2)%5 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<5),Nat.mod_eq_of_lt (by omega : j/2<5)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have same (i : Fin 5) : s (2*i.val) = e i false ∧ s (2*i.val+1) = e i true := by
    have a : 2*i.val/2=i.val := by omega
    have b : (2*i.val+1)/2=i.val := by omega
    have c : (2*i.val)%2=0 := by omega
    have d : (2*i.val+1)%2=1 := by omega
    simp [s,pair,a,b,c,d,Nat.mod_eq_of_lt i.isLt]
  have sp (j : Nat) (hj : j < 5) : H.Adj (s (2*j)) (s (2*j+1)) := by
    obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
    rw [h1,h2]
    exact edges ⟨j,hj⟩
  have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 10 ∧ x = s j := by
    obtain ⟨i,b,rfl⟩ := h
    have il := i.isLt
    cases b
    · exact ⟨2*i.val, by omega, (same i).1.symm⟩
    · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
  have hm := reps_matching injective edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card injective]
    exact maximum N h
  apply matching_five_supported_bounds_of_exceptions G H s inj sp sub strong free _ Δ cap remaining (by omega)
  intro x y hxy
  by_contra! no
  have nx := (reps_unmatched_iff e x).2 (fun h => by
    obtain ⟨j,hj,h⟩ := one h
    exact no.1 j hj h)
  have ny := (reps_unmatched_iff e y).2 (fun h => by
    obtain ⟨j,hj,h⟩ := one h
    exact no.2 j hj h)
  exact unmatched_independent hm hmax nx ny hxy.ne hxy

#print axioms matching_five_bounds_of_exceptions
end C8Skeleton
