import URMJoinView

namespace URMForestLift.Reduction.Graph
open Finset URMTreewidth Numbering Summary.Bits
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {x y : V}
    {G : SimpleGraph V} {t n m : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

theorem edge_pin (φ : ℚ ↪o ℚ) (a b : ℕ) (hx : ρ x = φ (a : ℚ)) (hy : ρ y = φ (b : ℚ)) :
    (data M ρ).weight s(x,y) = scaled φ (toLex (min a b,!flag M s(x,y))) := by
  change toLex (min (ρ (ends s(x,y)).1) (ρ (ends s(x,y)).2),!flag M s(x,y)) =
    toLex (φ ((min a b : ℕ) : ℚ),!flag M s(x,y))
  have mono : Monotone (fun n : ℕ => (n : ℚ)) := fun _ _ h => Nat.cast_le.mpr h
  have cast : ((min a b : ℕ) : ℚ) = min (a : ℚ) (b : ℚ) := mono.map_min a b
  rw [cast,φ.monotone.map_min,← hx,← hy]
  rcases orientation x y with ⟨u,v⟩|⟨u,v⟩
  · rw [← u,← v]
  · rw [← u,← v,min_comm (ρ y)]

variable [LinearOrder (Sym2 V)]

def edge_view (h : (NiceTD.introE x y td).SubtreeValid G t)
    (L : Source M ρ td) {f : V → Fin (t+1)} (fit : Program.InjectiveOnBag td.bag f)
    (u : Row (t+1) n m) (A : RowMap L u f) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment u i))
    (ax : x ∈ satVerts M) (ay : y ∈ satVerts M)
    (rx : ρ x = φ (vertexRank u (f x) : ℚ)) (ry : ρ y = φ (vertexRank u (f y) : ℚ)) :
    Presentation (Edge.pairs u (f x) (f y)) (Edge.scores u (f x) (f y) (flag M s(x,y)))
      (splice L.reduced.tree ends) (data M ρ).weight (↑L.reduced.tree.edges ∪ {s(x,y)}) := by
  let p := fun i => (A.priv i).val
  let r := (Fin.elim0 : Fin 0 → V)
  refine present (edge_names h L) A.name (singleName s(x,y)) (decodeSlots (boundary M td) f p r)
    (edge_slots L fit A.priv) φ _ _ _ _ ?_ ?_
  · intro i
    try dsimp only
    rw [Edge.score_old,splice,if_pos (A.name i).property]
    refine ⟨?_,old i⟩
    have read := A.incidence i
    try dsimp only at read
    rw [← left_pair (boundary M td) f p r (u.2.2.1 i)] at read
    simp only [Edge.pairs,Edge.appendOne,Equiv.symm_apply_apply]
    exact read
  · intro i
    have miss : s(x,y) ∉ L.reduced.tree.edges := fun hit =>
      Set.disjoint_left.mp (edge_names h L) hit (Set.mem_singleton _)
    try dsimp only
    rw [Subsingleton.elim i 0,Edge.score_new]
    refine ⟨?_,edge_pin φ _ _ rx ry⟩
    have sub : Program.InjectiveOnBag (boundary M td) f :=
      fun i hi j hj => fit i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
    have dx := decode_bag sub p r x (mem_inter.mpr ⟨h.2.1,ax⟩)
    have dy := decode_bag sub p r y (mem_inter.mpr ⟨h.2.2.1,ay⟩)
    have eq : (singleName s(x,y) 0).val = s(x,y) := rfl
    rw [eq,splice,if_neg miss]
    simp only [Edge.pairs,Edge.appendOne,Equiv.symm_apply_apply]
    change Same (decodeSlots (boundary M td) f p r (RowJoin.embed (t+1) n 0 (.inl (f x))),
      decodeSlots (boundary M td) f p r (RowJoin.embed (t+1) n 0 (.inl (f y))))
      (some (ends s(x,y)).1,some (ends s(x,y)).2)
    rw [dx,dy]
    rcases orientation x y with ⟨u,v⟩|⟨u,v⟩
    · left; rw [← u,← v]
    · right; rw [← u,← v] <;> rfl

theorem edge_readback (h : (NiceTD.introE x y td).SubtreeValid G t)
    (L : Source M ρ td) {f : V → Fin (t+1)} (fit : Program.InjectiveOnBag td.bag f)
    (u : Row (t+1) n m) (A : RowMap L u f) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment u i))
    (ax : x ∈ satVerts M) (ay : y ∈ satVerts M) (act : Edge.Active u (f x) (f y))
    (rx : ρ x = φ (vertexRank u (f x) : ℚ)) (ry : ρ y = φ (vertexRank u (f y) : ℚ)) :
    ∃ s, On ends (data M ρ).weight (inputsAt M (.introE x y td)) s ∧
      (∀ i, s (edgeEnum h L A.name i).val ↔
        decision (Edge.pairs u (f x) (f y)) (Edge.scores u (f x) (f y) (flag M s(x,y))) i) ∧
      ((Edge.branch u (f x) (f y) (flag M s(x,y))).isSome = true ↔
        Edge.Permitted u (f x) (f y) (flag M s(x,y)) ∧
        Preserved (data M ρ).weight (inputsAt M (.introE x y td)) s) :=
  edge_original h L u _ _ act ax ay (edge_view h L fit u A φ old ax ay rx ry)

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.edge_pin
#print axioms URMForestLift.Reduction.Graph.edge_readback
