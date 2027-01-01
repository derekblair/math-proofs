import MathProofs.HasseJump.SlotPackets

/-! # Cost of all histogram evaluations for a slot query

A grid consists of the prepared packets for all pairs of multiplicities.
The machine maps the shared-memory evaluator over it once. The bound
excludes the constructor and the rational extraction.
-/
namespace HasseJump.Clique.Slots.Packets
open HasseTreedepth Param Finset
open Frontier.Transfer (listBudget listBudget_bound)
open Extrema.Program (scale prepare_size poly_budget)
open scoped Classical
noncomputable section

def extent (n k L : ℕ) :=
  let w := (2*n)^2
  2*n+1 + scale (n+w) (k+2) (L * (1+4*w))

private theorem scale_le {n n' k L L' : ℕ} (a : n ≤ n') (b : L ≤ L') :
    scale n k L ≤ scale n' k L' :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add a b) _) _

private theorem probe_scale {V K : Type} [DecidableEq V] [Fintype V] [Fintype K]
    (t : Term V K) (p : Request V) (dis : Disjoint (marks p false) (marks p true))
    {a b : ℕ} (ha : a ≤ (marks p false).card) (hb : b ≤ (marks p true).card) :
    let W := LeafCopies (marks p false) (marks p true) a b
    let owner := copyOwner (marks p false) (marks p true) a b
    scale (Fintype.card (V ⊕ W)) (Fintype.card (Paint K)) (probe owner t).nodes ≤
      extent (Fintype.card V) (Fintype.card K) t.nodes := by
  let W := LeafCopies (marks p false) (marks p true) a b
  let owner := copyOwner (marks p false) (marks p true) a b
  have bound := decorate_nodes owner (probeLeaves owner) t
  rw [(probeLeaves_perm owner).length_eq,Finset.length_toList,card_univ] at bound
  have w := card_leafCopies_le dis ha hb
  simp only [Paint,Fintype.card_sum,Fintype.card_bool,extent]
  refine le_trans (scale_le (Nat.add_le_add_left w (Fintype.card V)) ?_) (Nat.le_add_left _ _)
  exact bound.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 w) 1))

private def allowance (c d s : ℕ) := listBudget s (listBudget s (c * (s+1)^d))

private theorem poly_allowance (c d : ℕ) : PolyIn (allowance c d) id := by
  have s : PolyIn (fun i : ℕ => i) id := PolyIn.self
  have p : PolyIn (fun i : ℕ => c * (i+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  have row := ((s.mul p).add s).add (PolyIn.const 1)
  exact ((s.mul row).add s).add (PolyIn.const 1)

theorem grid_size :
    ∃ C e : ℕ, ∀ {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
      (t : Term V K) (p : Request V), Disjoint (marks p false) (marks p true) →
      csize (grid t p) ≤ C * (extent (Fintype.card V) (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨c,d,h⟩ := poly_budget
  obtain ⟨C,e,outer⟩ := poly_allowance c d
  refine ⟨C,e,?_⟩
  intro V K _ _ _ _ t p dis
  let s := extent (Fintype.card V) (Fintype.card K) t.nodes
  have len (b : Bool) : (marks p b).card+1 ≤ s := by
    have h := card_le_univ (marks p b)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at h
    exact (Nat.succ_le_succ h).trans (Nat.le_add_right _ _)
  refine le_trans ?_ (outer s)
  unfold grid allowance
  apply listBudget_bound (by rw [List.length_map,List.length_range]; exact len false)
  intro row hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  apply listBudget_bound (by rw [List.length_map,List.length_range]; exact len true)
  intro item hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  let W := LeafCopies (marks p false) (marks p true) a b
  let u := probe (copyOwner (marks p false) (marks p true) a b) t
  have bound := probe_scale t p dis (Nat.le_of_lt_succ (List.mem_range.mp ha))
    (Nat.le_of_lt_succ (List.mem_range.mp hb))
  have inner := h (Fintype.card (V ⊕ W),Fintype.card (Paint K),u.nodes)
  exact (prepare_size u).trans (inner.trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ bound) d)))

theorem grid_time (M : CostModel) :
    ∃ (τ : Matrix → ℕ) (C e : ℕ), M.Runs run τ ∧
      ∀ {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
        (t : Term V K) (p : Request V), Disjoint (marks p false) (marks p true) →
        τ (grid t p) ≤ C * (extent (Fintype.card V) (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨τ,exec,c,d,time⟩ := (pts_run (M := M)).1
  obtain ⟨a,b,size⟩ := grid_size
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  have inner : PolyIn (fun i : ℕ => a * (i+1)^b) id := ⟨a,b,fun _ => le_rfl⟩
  obtain ⟨C,e,h⟩ := PolyIn.comp (f := fun i : ℕ => a * (i+1)^b) outer inner
  refine ⟨τ,C,e,exec,?_⟩
  intro V K _ _ _ _ t p dis
  exact (time (grid t p)).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.succ_le_succ (size t p dis)) d)).trans
    (h (extent (Fintype.card V) (Fintype.card K) t.nodes)))

end
end HasseJump.Clique.Slots.Packets
