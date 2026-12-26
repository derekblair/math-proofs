import MathProofs.Erdos151.RamseySearch

/-! Six explicit finite tests, in two independent groups of three.
Orders and edge counts below refer only to the induced graph on
the nonneighbors of the root. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {v x y w : V}

structure Cases28 : Prop where
  five : NoLayer 7 5 18 22 5 57 62
  six : NoLayer 7 6 18 21 6 49 56
  seven : NoLayer 7 7 18 20 7 49 49

structure Cases41 (r : ℕ) : Prop where
  six : NoLayer 9 6 r 34 6 117 130
  seven : NoLayer 9 6 r 33 7 107 121
  eight : NoLayer 9 6 r 32 8 96 112

theorem Saturated.degree_five [Fintype V] (h : Saturated G S 7)
    (n : S.card = 28) (m : v ∈ S) (d : (neighborsIn G S v).card = 5) :
    mass G (dual G S v) ≤ 124 := by
  have c := h.local_count m
  rw [n,d] at c
  have split := h.toThin.mass_split m
  have t := h.toThin.outside (insert_subset m
    (show neighborsIn G S v ⊆ S from filter_subset _ _))
  have out : v ∉ neighborsIn G S v := fun u => (mem_neighbors.mp u).2.ne rfl
  rw [sum_insert out,card_insert_of_notMem out,d,n] at t
  obtain ⟨e,eq⟩ := mass_even G (dual G S v)
  unfold rowsum at *
  omega

theorem ramsey_28_of_cases [Fintype V] (tests : Cases28) (S : Finset V) :
    RamseyOn S 28 8 := by
  apply ramsey_of_saturated (k := 7)
  intro F U n h
  have low : ∀ x ∈ U, 5 ≤ (neighborsIn F U x).card := fun _ => h.min28 n
  have bounds (v) (m : v ∈ U) := (edge_bounds 6 (by decide) (h.toThin.away m)).2
  by_cases five : ∃ v ∈ U, (neighborsIn F U v).card = 5
  · obtain ⟨v,m,d⟩ := five
    have q : (dual F U v).card = 22 := by have := dual_size (G := F) m; omega
    have lb := bounds v m
    rw [q] at lb
    exact h.extension m q d low ramsey_six lb (h.degree_five n m d) tests.five
  have lower (x) (m : x ∈ U) : 6 ≤ (neighborsIn F U x).card := by
    have := low x m
    have : (neighborsIn F U x).card ≠ 5 := fun e => five ⟨x,m,e⟩
    omega
  by_cases full : Uniform F U 7
  · obtain ⟨v,m⟩ := card_pos.mp (show 0 < U.card by omega)
    have d := full v m
    have q : (dual F U v).card = 20 := by have := dual_size (G := F) m; omega
    have eq := h.toThin.mass_split m
    rw [full.count,n,full.rows,d] at eq
    exact h.extension m q d (fun x mx => (full x mx).ge) ramsey_six
      (by omega) (by omega) tests.seven
  obtain ⟨v,m,small,le⟩ := h.toThin.choose_root full
  have d : (neighborsIn F U v).card = 6 := by have := lower v m; omega
  have q : (dual F U v).card = 21 := by have := dual_size (G := F) m; omega
  have lb := bounds v m
  rw [q] at lb
  exact h.extension m q d lower ramsey_six lb (by omega) tests.six

theorem ramsey_41_of_cases [Fintype V] {r : ℕ}
    (ram : ∀ T : Finset V, RamseyOn T r 8) (tests : Cases41 r) (S : Finset V) :
    RamseyOn S 41 10 := by
  apply ramsey_of_saturated (k := 9)
  intro F U n h
  have irr : ¬ Uniform F U 9 := by
    intro full
    obtain ⟨e,eq⟩ := mass_even F U
    rw [full.count,n] at eq
    omega
  obtain ⟨v,m,small,le⟩ := h.toThin.choose_root irr
  have low : ∀ x ∈ U, 6 ≤ (neighborsIn F U x).card := fun _ => h.min41 n
  obtain ⟨e,even⟩ := mass_even F (dual F U v)
  have lower := low v m
  have b := dual_size (G := F) m
  have lb := (edge_bounds 8 (by decide) (h.toThin.away m)).2
  by_cases d : (neighborsIn F U v).card = 6
  · have q : (dual F U v).card = 34 := by omega
    rw [q] at lb
    change 236 ≤ mass F (dual F U v) at lb
    exact h.extension m q d low ram (by omega) (by omega) tests.six
  by_cases d' : (neighborsIn F U v).card = 7
  · have q : (dual F U v).card = 33 := by omega
    rw [q] at lb
    change 216 ≤ mass F (dual F U v) at lb
    exact h.extension m q d' low ram (by omega) (by omega) tests.seven
  have eq : (neighborsIn F U v).card = 8 := by omega
  have q : (dual F U v).card = 32 := by omega
  rw [q] at lb
  change 196 ≤ mass F (dual F U v) at lb
  exact h.extension m q eq low ram (by omega) (by omega) tests.eight

end Erdos151
