import MathProofs.DyadicRank.StoredCutDegree

/-! Split a two-step walk according to the location of its middle
vertex. In the target part the right column can be used unchanged
on the source part as well, for both directions of all deeper cuts. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
variable {I K : Type} [CommRing K] {n b h r : ℕ}
variable {N : Fin n → List (Fin n)} {s t : Finset (Fin n)} {z : Fin n → Scalar I K}

def walk (N : Fin n → List (Fin n)) (s : Finset (Fin n)) (z : Fin n → Scalar I K)
    (x y : Fin n) := ∑ i ∈ s, Sparse.edge (Scalar I K) N x i * z i * Sparse.edge (Scalar I K) N i y

def forward (N : Fin n → List (Fin n)) (s : Finset (Fin n)) (z u : Fin n → Scalar I K)
    (x : Fin n) := ∑ i ∈ s.filter (fun i => i ∈ N x), u i * z i

def backward (N : Fin n → List (Fin n)) (t : Finset (Fin n)) (z v : Fin n → Scalar I K)
    (y : Fin n) := ∑ i ∈ t.filter (fun i => y ∈ N i), v i * z i

theorem forward_eq (N : Fin n → List (Fin n)) (s : Finset (Fin n))
    (z u : Fin n → Scalar I K) (x : Fin n) :
    forward N s z u x = ∑ i ∈ s, (Sparse.edge (Scalar I K) N x i * z i) * u i := by
  rw [forward,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ N x <;> simp [Sparse.edge,hi,mul_comm]

theorem backward_eq (N : Fin n → List (Fin n)) (t : Finset (Fin n))
    (z v : Fin n → Scalar I K) (y : Fin n) :
    backward N t z v y = ∑ i ∈ t, (Sparse.edge (Scalar I K) N i y * z i) * v i := by
  rw [backward,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : y ∈ N i <;> simp [Sparse.edge,hi,mul_comm]

theorem source_part (ha : Low s t (fun _ => b) r (Sparse.edge (Scalar I K) N))
    (hz : ∀ i, Can ∅ h (z i)) : Low s t (price N b h) r (walk N s z) := by
  obtain ⟨w,hw,hp,he⟩ := ha
  refine ⟨send (forward N s z) w,by simpa [send] using hw,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    refine ⟨fun x _ => ?_,fun y hy => ((hp u hu).2 y hy).raise (price_base N b h y)⟩
    apply sparse_sum N x (s.filter fun i => i ∈ N x) u.1 z (fun i hi => (hp u hu).1 i (mem_filter.mp hi).1) hz
    exact (card_le_card (show s.filter (fun i => i ∈ N x) ⊆ outSet N x from
      fun i hi => List.mem_toFinset.mpr (mem_filter.mp hi).2)).trans (Nat.le_add_right _ _)
  · intro x _ y hy
    rw [send_eq s _ _ (fun a i => Sparse.edge (Scalar I K) N a i * z i) x y
      (fun u => forward_eq N s z u x),combine,walk]
    exact sum_congr rfl fun i hi => by rw [he i hi y hy]

theorem target_part (ha : Low s t (fun _ => b) r (Sparse.edge (Scalar I K) N))
    (hz : ∀ i, Can ∅ h (z i)) (v : Finset (Fin n)) :
    Low s v (price N b h) r (walk N t z) := by
  obtain ⟨w,hw,hp,he⟩ := ha
  refine ⟨rev (send (backward N t z) (rev w)),by simpa [rev,send] using hw,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    refine ⟨fun x hx => ((hp f hf).1 x hx).raise (price_base N b h x),fun y _ => ?_⟩
    apply sparse_sum N y (t.filter fun i => y ∈ N i) f.2 z (fun i hi => (hp f hf).2 i (mem_filter.mp hi).1) hz
    exact (card_le_card (show t.filter (fun i => y ∈ N i) ⊆ inSet N y from
      fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩)).trans (Nat.le_add_left _ _)
  · intro x hx y _
    rw [entry_rev,send_eq t _ _ (fun a i => Sparse.edge (Scalar I K) N i a * z i) y x
      (fun u => backward_eq N t z u y),combine,walk]
    exact sum_congr rfl fun i hi => by rw [entry_rev,he x hx i hi]; ring

end DyadicRank.StoredCut
