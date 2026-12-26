import URMTransition

namespace URMForestLift.Reduction
variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

theorem Trace.vertices_subset (tr : Trace w b g l r) : r.vertices ⊆ g.vertices := by
  induction tr with
  | stop => exact Finset.Subset.refl _
  | alone _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)
  | step _ _ _ _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)

/-- Separation of the original pieces suffices even after one contraction
history. The first exterior contains all right inputs, including rejects. -/
theorem Trace.join_exteriors (tr : Trace w b g l r) (h : Tree F V) (c : Set F)
    (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ b)
    (inside : ∀ j ∈ c, (h.ends j).1 ∈ h.vertices ∧ (h.ends j).2 ∈ h.vertices) :
    Exterior g b (fun j : c => h.ends j.val) ∧
    Exterior h b (fun i : ↥r.edges => r.ends i.val) := by
  constructor
  · intro x hx out j
    obtain ⟨u,v⟩ := inside j.val j.property
    change (h.ends j.val).1 ≠ x ∧ (h.ends j.val).2 ≠ x
    exact ⟨fun eq => out (sep x hx (eq ▸ u)),fun eq => out (sep x hx (eq ▸ v))⟩
  · intro x hx out i
    obtain ⟨u,v⟩ := r.inside i.val i.property
    change (r.ends i.val).1 ≠ x ∧ (r.ends i.val).2 ≠ x
    exact ⟨fun eq => out (sep x (tr.vertices_subset (eq ▸ u)) hx),
      fun eq => out (sep x (tr.vertices_subset (eq ▸ v)) hx)⟩

namespace Piece
variable [LinearOrder F] {h z : Tree F V} {v : F → W} {n : List (V × Option F)}

def joinEnds (z : Tree F V) (r : Tree E V) : F ⊕ ↥r.edges → V × V :=
  Sum.elim z.ends (fun i => r.ends i.val)

def joinWeights (v : F → W) (w : E → W) (r : Tree E V) : F ⊕ ↥r.edges → W :=
  Sum.elim v (fun i => w i.val)

theorem joinInside (z : Tree F V) (r : Tree E V) :
    ∀ i, active z i → (joinEnds z r i).1 ∈ z.vertices ∪ r.vertices ∧
      (joinEnds z r i).2 ∈ z.vertices ∪ r.vertices := by
  rintro (j|i) hi
  · obtain ⟨u,v⟩ := z.inside j hi
    exact ⟨Finset.mem_union_left _ u,Finset.mem_union_left _ v⟩
  · obtain ⟨u,v⟩ := r.inside i.val i.property
    exact ⟨Finset.mem_union_right _ u,Finset.mem_union_right _ v⟩

/-- The ambient right names can include dead slots. They never enter
the greedy scan. A total order on the tagged IDs fixes the tie rule. -/
instance activeDecidable (z : Tree F V) : DecidablePred (active z : F ⊕ E → Prop) := by
  rintro (j|i)
  · exact inferInstanceAs (Decidable (j ∈ z.edges))
  · exact isTrue trivial

variable [Fintype V] [Fintype F] [LinearOrder (F ⊕ ↥r.edges)]

def joinStep (z : Tree F V) (v : F → W) (w : E → W)
    (sel : W → Bool) (bag : b ⊆ z.vertices) :=
  transition (joinEnds z r) (joinWeights v w r) (active z)
    (z.vertices ∪ r.vertices) b sel
    (fun _ hx => Finset.mem_union_left _ (bag hx)) (joinInside z r)

/-- No exterior hypotheses or intermediate runs. Every full run gives
the verdict of the deterministic test on the two compressed children. -/
theorem joinStep_iff [Finite E] (tr : Trace w b g l r) (ts : Trace v b h n z)
    {a : Set E} {c : Set F} (bag : b ⊆ z.vertices)
    (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ b)
    (inside : ∀ j ∈ c, (h.ends j).1 ∈ h.vertices ∧ (h.ends j).2 ∈ h.vertices)
    (left : On g.ends w a (fun e => e ∈ g.edges))
    (right : On h.ends v c (fun e => e ∈ h.edges))
    (sel : W → Bool)
    (ok : ∀ i ∈ a, sel (w i) = true → i ∈ g.edges)
    (good : ∀ i ∈ c, sel (v i) = true → i ∈ h.edges) :
    (joinStep (r := r) z v w sel bag).isSome = true ↔
      ∀ u, On (Sum.elim g.ends (fun j : c => h.ends j.val))
        (Sum.elim w (fun j => v j.val)) (inputs a) u →
        Safe (glued g (fun j : c => h.ends j.val) w (fun j => v j.val)
          (fun x => sel x = true) id) (inputs a) u := by
  obtain ⟨out,other⟩ := tr.join_exteriors h c sep inside
  have small := accepted_on (joinEnds z r) (joinWeights v w r) (active z)
  unfold joinStep
  rw [transition_ok _ _ _ _ _ _ _ _ (id : V → V)]
  constructor
  · intro safe u full
    exact (finiteDoubleSafe tr ts out other left right (fun x => sel x = true)
      id ok good full small).mpr safe
  · intro safe
    obtain ⟨u,full⟩ := finite_run (Sum.elim g.ends (fun j : c => h.ends j.val))
      (Sum.elim w (fun j => v j.val)) (inputs a)
    exact (finiteDoubleSafe tr ts out other left right (fun x => sel x = true)
      id ok good full small).mp (safe u full)

end Piece
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.vertices_subset
#print axioms URMForestLift.Reduction.Trace.join_exteriors
#print axioms URMForestLift.Reduction.Piece.joinInside
#print axioms URMForestLift.Reduction.Piece.joinStep_iff
