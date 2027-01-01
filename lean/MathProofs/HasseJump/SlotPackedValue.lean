import MathProofs.HasseJump.SlotPackets
import MathProofs.HasseJump.SlotDenominator

/-! # One evaluation point for all conditioned sizes

Read each augmented histogram at the same power of two. Only the
two multiplicity grids need interpolation. The resulting value has
one carry-free field per size, even if the augmented inputs do not.
-/
namespace HasseJump.Clique.Slots.Packed
open Grid Finset PrefixRank
open scoped Classical

def project (x : ℕ → ℚ) (u v : ℕ) (f : ℕ → ℕ → ℚ) :=
  applyGrid x u (pick u) fun a => applyGrid x v (pick 0) (f a)

private theorem atom (i k : ℕ) {r s u v : ℕ} (hr : r ≤ u) (hs : s ≤ v) :
    project (copies i) u v (fun a b => monomial k r s a b i) =
      if r = u ∧ s = 0 then point i ^ k else 0 := by
  have inner (a : ℕ) :
      applyGrid (copies i) v (pick 0) (fun b => monomial k r s a b i) =
        (point i ^ k * pick 0 s) * copies i a ^ r := by
    unfold monomial
    rw [factor,power (copies_injective i) v _ hs]
    ring
  unfold project
  simp_rw [inner]
  rw [factor,power (copies_injective i) u _ hr]
  by_cases e : r = u <;> by_cases f : s = 0 <;> simp [pick,e,f]

def evaluateGrid (m : ℕ) (xs : Packets.Data) (a b : ℕ) :=
  Packets.polynomial ((xs.getD a []).getD b []) ((2^m : ℕ) : ℚ)

variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def count (C : V → V → Bool) (p : Request V) (j : ℕ) :=
  (fiber bit (atSize C j) p).card

theorem count_small (C : V → V → Bool) (p : Request V) (j : ℕ) :
    count C p j < 2^(2*Fintype.card V+1) := by
  have bound : count C p j ≤ 2^(2*Fintype.card V) :=
    family_bound (E := C) (fiber bit (atSize C j) p) fun _ h =>
      (mem_filter.mp (mem_filter.mp ((mem_fiber bit _).mp h).1).1).2
  rw [pow_succ]
  have : 0 < 2^(2*Fintype.card V) := Nat.pow_pos (by decide)
  omega

private theorem project_sample (C : V → V → Bool) (p : Request V)
    (dis : Disjoint (marks p false) (marks p true)) (i : ℕ) :
    project (copies i) (marks p false).card (marks p true).card
      (fun a b => sample C p a b i) =
      ∑ S ∈ fiber bit (family C) p, point i ^ cardRel S := by
  let f := fun (S : SignedDecisions.Selection V) (a b : ℕ) =>
    monomial (cardRel S) (vacant (marks p false) S) (vacant (marks p true) S) a b i
  have eq : (fun a b => sample C p a b i) = fun a b => ∑ S ∈ family C, f S a b :=
    funext fun a => funext fun b => expansion_sample C p dis a b i
  rw [eq,project]
  simp_rw [distribute]
  change (∑ S ∈ family C, project (copies i) (marks p false).card (marks p true).card (f S)) = _
  have sub : fiber bit (family C) p = (family C).filter (accepts bit p) := by
    ext S
    rw [mem_fiber,mem_filter]
  rw [sub,sum_filter]
  apply sum_congr rfl
  intro S _
  have hr : vacant (marks p false) S ≤ (marks p false).card := card_filter_le _ _
  have hs : vacant (marks p true) S ≤ (marks p true).card := card_filter_le _ _
  unfold f
  simp only [atom i (cardRel S) hr hs,vacant_iff]

private theorem group_sizes (C : V → V → Bool) (p : Request V) (z : ℚ) :
    (∑ S ∈ fiber bit (family C) p, z ^ cardRel S) =
      ∑ j ∈ range (Fintype.card V+1), (count C p j : ℚ) * z^j := by
  have maps : ∀ S ∈ fiber bit (family C) p, cardRel S ∈ range (Fintype.card V+1) :=
    fun S h => mem_range.mpr (Nat.lt_succ_of_le (degree_le (C := C) S ((mem_fiber bit _).mp h).1))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j _
  have same : (fiber bit (family C) p).filter (fun S => cardRel S = j) =
      fiber bit (atSize C j) p := by
    ext S
    simp only [atSize,mem_filter,mem_fiber]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  calc
    _ = ∑ _S ∈ (fiber bit (family C) p).filter (fun S => cardRel S = j), z^j := by
      apply sum_congr rfl
      intro S h
      rw [(mem_filter.mp h).2]
    _ = _ := by rw [same,sum_const,nsmul_eq_mul,count]

variable {K : Type} [DecidableEq K] {C : V → V → Bool} {t : Term V K}

theorem project_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (p : Request V)
    (dis : Disjoint (marks p false) (marks p true)) (m : ℕ) :
    project (nodes m) (marks p false).card (marks p true).card
      (evaluateGrid m (Packets.run (Packets.grid t p))) =
      ((∑ j ∈ range (Fintype.card V+1), count C p j * (2^m)^j : ℕ) : ℚ) := by
  let i := 2^m - 1
  have z : point i = ((2^m : ℕ) : ℚ) := by
    have e : i+1 = 2^m := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    unfold point
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun j : ℕ => (j : ℚ)) e
  have x : nodes m = copies i := by funext a; rw [copies,z,nodes]
  have cast (j : ℕ) : ((count C p j * (2^m)^j : ℕ) : ℚ) =
      (count C p j : ℚ) * point i ^ j := by rw [Nat.cast_mul,Nat.cast_pow,← z]
  rw [x,Nat.cast_sum]
  simp only [cast]
  rw [← group_sizes,← project_sample C p dis i]
  unfold project applyGrid
  apply sum_congr rfl
  intro a ha
  apply congrArg (weights (copies i) (marks p false).card (pick (marks p false).card) a * ·)
  apply sum_congr rfl
  intro b hb
  have link := Packets.read_eq h d hd p (mem_range.mp ha) (mem_range.mp hb) i
  rw [Packets.read,observations,probe_value _ h d hd] at link
  unfold sample
  rw [evaluateGrid,← z,link]

end HasseJump.Clique.Slots.Packed
