import MathProofs.Erdos151.RamseyPlaced112

/-! Count only incidences with the independent marks. No ambient graph,
pair uniqueness or six-row restoration is needed in the new tests. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Placed112

variable {G : SimpleGraph W} {T M : Finset W}

private theorem point (h : Placement G T M) (x : W) (i : x ∈ T \ M) :
    (neighborsIn G M x).card + 2*(if neighborsIn G M x = ∅ then 1 else 0) +
      (∑ a ∈ M, if neighborsIn G M x = {a} then 1 else 0) = 2 := by
  have bound := h.small x i
  by_cases one : (neighborsIn G M x).card = 1
  · obtain ⟨a,eq⟩ := card_eq_one.mp one
    have j : a ∈ M := (mem_neighbors.mp (show a ∈ neighborsIn G M x by simp [eq])).1
    simp [eq,j]
  have none (a : W) : neighborsIn G M x ≠ {a} := fun eq =>
    one (by rw [eq,card_singleton])
  simp only [none,ite_false,sum_const_zero,add_zero]
  split
  next eq => simp [eq]
  next ne =>
    have : (neighborsIn G M x).card ≠ 0 := mt card_eq_zero.mp ne
    omega

theorem Placement.incidence (h : Placement G T M) :
    links G M T + 28 = 2*T.card := by
  have p := sum_congr rfl (point h)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,h.blanks,
    sum_comm (s := T \ M) (t := M)] at p
  have priv (a : W) (j : a ∈ M) :
      (∑ x ∈ T \ M, if neighborsIn G M x = {a} then 1 else 0) = 4 := by
    rw [← card_filter,h.privateCount a j]
  have d := card_sdiff_add_card_eq_card h.sub
  rw [h.four] at d
  rw [sum_congr rfl priv,sum_const,smul_eq_mul,h.four,sum_const,smul_eq_mul] at p
  have balance := links_add (G := G) (U := M) (show Disjoint (T \ M) M from sdiff_disjoint)
  rw [sdiff_union_of_subset h.sub,links_independent h.independent] at balance
  rw [links_flip]
  unfold links at balance ⊢
  omega

/-- A condition on independent quadruples in cap-seven graphs alone. -/
def Bound (n e : ℕ) : Prop :=
  ∀ {G : SimpleGraph W} {T M : Finset W}, Thin G T 7 → T.card = n → mass G T = 2*e →
    M ⊆ T → M.card = 4 → Independent G M →
    ((T \ M).filter fun x => neighborsIn G M x = ∅).card = 2 →
    2*n ≤ links G M T + 26

theorem exclude {n e : ℕ} (b : Bound n e) : Exclude n e := by
  intro G S M v h _ i p nT m
  have high := b (h.away i) nT m p.sub p.four p.independent p.blanks
  have low := p.incidence
  omega

end Erdos151.Placed112
