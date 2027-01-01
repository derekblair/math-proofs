import MathProofs.HasseJump.BagIncidenceFillStep

/-! # Charging all missing pairs at one width

Every visited accumulator is at most the size of the original list
of attempts. The guess is computed once and passed to the entire fold.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param

variable {d : Question → Bool} {M : CostModel} {b : ℕ → ℕ} {t : Question → ℕ}

private theorem state_size (d : Question → Bool) (q : Poset × ℕ)
    {p : Saved × (ℕ × ℕ)} (hp : p ∈ foldAccs (insertIf d q) [] (jobs q)) :
    csize (q,p.1,p.2) ≤ csize q + 2 * csize (jobs q) + 2 := by
  obtain ⟨j,_,eq,m⟩ := mem_foldAccs hp
  have state : csize p.1 ≤ csize (jobs q) := by
    rw [eq]
    refine (saved_size d q ((jobs q).take j)).trans ?_
    have splitSize := csize_append ((jobs q).take j) ((jobs q).drop j)
    rw [List.take_append_drop] at splitSize
    have := one_le_csize ((jobs q).drop j)
    omega
  have item := csize_le_of_mem m
  change csize q + (csize p.1 + csize p.2 + 1) + 1 ≤ _
  omega

theorem complete_time (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (complete d) u ∧ PolyIn u (fun q => b q.2 + csize q) := by
  obtain ⟨u,step,C,e,bound⟩ := insert_time run cost
  have js := pts_jobs (M := M)
  obtain ⟨_,setup,init⟩ := (PTS.ident.pair ((PTS.const ([] : Saved)).pair js)).1
  let scale := fun q : Poset × ℕ => b q.2 + csize q
  let cap := fun q => scale q + 2 * csize (jobs q) + 2
  let unit := fun q => C * (cap q + 1)^e
  have self : PolyIn scale scale := PolyIn.self
  have input : PolyIn (fun q : Poset × ℕ => csize q) scale :=
    self.mono fun _ => Nat.le_add_left _ _
  have size := PolyIn.comp (f := id) js.2 input
  have count : PolyIn (fun q => (jobs q).length) scale := size.mono fun _ => length_le_csize _
  have pc : PolyIn cap scale := (self.add ((PolyIn.const 2).mul size)).add (PolyIn.const 2)
  have power : PolyIn (fun z : ℕ => C * (z+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  have charge : PolyIn unit scale := PolyIn.comp (f := cap) power pc
  have before := PolyIn.comp (f := id) init input
  have runAll := M.comp setup (M.foldl step)
  refine ⟨_,M.mono runAll ?_,
    before.add (((count.mul charge).add count).add (PolyIn.const 1))⟩
  intro q
  let history := foldAccs (insertIf d q) [] (jobs q)
  have each : ∀ p ∈ history, u (q,p.1,p.2) ≤ unit q := by
    intro p m
    refine (bound (q,p.1,p.2)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _))
    change b q.2 + csize (q,p.1,p.2) ≤ b q.2 + csize q + 2 * csize (jobs q) + 2
    have h := state_size d q m
    omega
  have sum := sum_map_le_of_mem (v := fun p : Saved × (ℕ × ℕ) => u (q,p.1,p.2)) each
  rw [show history.length = (jobs q).length from foldAccs_length _ _ _] at sum
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right sum _) _) _

theorem result_time (ok : Correct d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (result d) u ∧
      PolyIn u (fun P => b (treewidth (HasseAdj P.code.rel)) + P.code.N) := by
  obtain ⟨_,solve,hv⟩ := value_time ok mono run cost
  obtain ⟨_,fill,hf⟩ := complete_time run cost
  obtain ⟨i,copy⟩ := M.ident (α := Poset)
  obtain ⟨j,keep⟩ := M.snd (α := Poset) (β := ℕ)
  let w := fun P : Poset => treewidth (HasseAdj P.code.rel)
  let scale := fun P : Poset => b (w P) + P.code.N
  have n : PolyIn (fun P : Poset => P.code.N) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have input := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have param : PolyIn (fun P => b (w P)) scale := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have size : PolyIn (fun P => csize (P,w P)) scale := by
    simp only [csize_prod,csize_nat]
    exact (input.add ((n.mono Atoms.width_size).add (PolyIn.const 1))).add (PolyIn.const 1)
  have charge := PolyIn.comp (f := fun P => (P,w P)) hf (param.add size)
  refine ⟨_,M.of_eq (M.comp (M.pair copy solve) (M.pair keep fill)) ?_,
    ((PolyIn.const i).add hv).add ((PolyIn.const j).add charge)⟩
  intro P
  rw [result,value_eq ok]

end HasseJump.Frontier.Exact.Incidence.Coded
