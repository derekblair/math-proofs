import MathProofs.HasseJump.ExpressionSpace

/-! # Generating the full candidate list on named tapes

Preserve the order and multiplicity of the typed pool, including
overlong candidates and invalid links. Screening occurs after generation.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax Frontier.Transfer

def candidates (n k : ℕ) (b : List Tape) : List Tape :=
  let xs := List.range n
  let ks := List.range k
  let triples := (ks ×ˢ ks) ×ˢ b
  (((ks.map (fun i => [(0,i,0)]) ++ (xs ×ˢ ks).map (fun p => [(1,p.2,p.1)])) ++
    triples.map (fun p => p.2 ++ [(3,p.1.1,p.1.2)])) ++
    triples.map (fun p => p.2 ++ [(4,p.1.1,p.1.2)])) ++
    (b ×ˢ b).map (fun p => p.1 ++ p.2 ++ [(2,0,0)])

variable {n k : ℕ}

theorem candidates_eq (b : Bank (Fin n) (Fin k)) :
    candidates n k (b.map named) = (pool (List.finRange n) (List.finRange k) b).map named := by
  simp only [candidates,pool,← List.map_coe_finRange_eq_range,List.map_product,
    List.map_append,List.map_map] <;> rfl

theorem pts_candidates {M : CostModel} :
    PTS M fun x : ℕ × ℕ × List Tape => candidates x.1 x.2.1 x.2.2 := by
  have xs : PTS M fun x : ℕ × ℕ × List Tape => List.range x.1 := PTS.range' PTS.fst
  have ks : PTS M fun x : ℕ × ℕ × List Tape => List.range x.2.1 := PTS.range' PTS.snd.fst'
  have b : PTS M fun x : ℕ × ℕ × List Tape => x.2.2 := PTS.snd.snd'
  have empty := PTS.map₂ (F := fun _ (i : ℕ) => ([(0,i,0)] : Tape)) ks
    (PTS.cons' ((PTS.const 0).pair (PTS.snd.pair (PTS.const 0))) (PTS.const []))
  have leaf := PTS.map₂ (F := fun _ (p : ℕ × ℕ) => ([(1,p.2,p.1)] : Tape)) (PTS.product' xs ks)
    (PTS.cons' ((PTS.const 1).pair (PTS.snd.snd'.pair PTS.snd.fst')) (PTS.const []))
  have unary := fun tag : ℕ => PTS.map₂
    (F := fun _ (p : (ℕ × ℕ) × Tape) => p.2 ++ [(tag,p.1.1,p.1.2)])
    (PTS.product' (PTS.product' ks ks) b)
    (PTS.append' PTS.snd.snd' (PTS.cons' ((PTS.const tag).pair PTS.snd.fst') (PTS.const [])))
  have fork := PTS.map₂ (F := fun _ (p : Tape × Tape) => p.1 ++ p.2 ++ [(2,0,0)])
    (PTS.product' b b) (PTS.append' (PTS.append' PTS.snd.fst' PTS.snd.snd') (PTS.const [(2,0,0)]))
  exact PTS.append' (PTS.append' (PTS.append' (PTS.append' empty leaf) (unary 3)) (unary 4)) fork

private theorem pool_nodes {b : Bank (Fin n) (Fin k)}
    (small : ∀ u ∈ b, u.nodes ≤ horizon n) {t : Term (Fin n) (Fin k)}
    (m : t ∈ pool (List.finRange n) (List.finRange k) b) :
    t.nodes ≤ 2*horizon n+1 := by
  simp only [pool,List.mem_append] at m
  rcases m with (((a|a)|a)|a)|a
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    rw [Term.nodes]
    omega
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
    rw [Term.nodes]
    omega
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
    have := small p.2 (List.mem_product.mp h).2
    rw [Term.nodes]
    omega
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
    have := small p.2 (List.mem_product.mp h).2
    rw [Term.nodes]
    omega
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
    have left := small p.1 (List.mem_product.mp h).1
    have right := small p.2 (List.mem_product.mp h).2
    rw [Term.nodes]
    omega

/-- Bound the tapes before the horizon check, even at a fork of two
terms that both already use the full budget. -/
theorem candidates_size (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G] (k j : ℕ) :
    csize (candidates n k ((bank d G (List.finRange n) (List.finRange k) j).map named)) ≤
      listBudget (trials n k (capacity n k)) (listBudget (2*horizon n+1) (2*k+n+9)) := by
  rw [candidates_eq]
  apply listBudget_bound
  · simpa only [List.length_map,List.length_finRange] using
      pool_bound d G (List.finRange n) (List.finRange k) j
  intro w m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  refine listBudget_bound ?_ (fun _ h => instruction (t := t) h)
  rw [named,encode_length]
  refine pool_nodes ?_ ht
  intro u hu
  simpa only [List.length_finRange] using (bank_entry hu).1

end HasseJump.Clique.Search.Coded
