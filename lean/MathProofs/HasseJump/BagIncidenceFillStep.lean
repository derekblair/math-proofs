import MathProofs.HasseJump.BagIncidenceFill

/-! # Cost of preparing each tentative insertion and retaining the answer -/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param Transfer.Traversal

abbrev Trial := (Poset × ℕ) × Saved × (ℕ × ℕ)

variable {M : CostModel}

theorem pts_jobs : PTS M jobs := by
  have n : PTS M fun P : Poset => P.code.N := pts_posetCode.comp pts_N
  have ids := PTS.range' n
  have pairs : PTS M pending :=
    PTS.filter₂ (P := fun P (p : ℕ × ℕ) => decide (p.1 < p.2) && !Pairs.edge P p.1 p.2)
      (PTS.product' ids ids) ((PTS.lt' PTS.snd.fst' PTS.snd.snd').and'
        (Pairs.pts_edge PTS.fst PTS.snd.fst' PTS.snd.snd').not')
  exact PTS.cond' (PTS.le' (PTS.const 2) PTS.snd) (PTS.fst.comp pairs) (PTS.const [])

theorem pts_edge {A : Type} [Code A] {P : A → Poset} {S : A → Saved} {X Y : A → ℕ}
    (p : PTS M P) (s : PTS M S) (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => edge (P a) (S a) (X a) (Y a) := by
  have seen : PTS M fun q : A × (ℕ × ℕ) => matchesPair (X q.1) (Y q.1) q.2 :=
    ((PTS.eq' (pts_up x) PTS.snd.fst').and' (PTS.eq' (pts_up y) PTS.snd.snd')).or'
      ((PTS.eq' (pts_up x) PTS.snd.snd').and' (PTS.eq' (pts_up y) PTS.snd.fst'))
  exact ((PTS.eq' x y).or' (Pairs.pts_edge p x y)).or' (pts_anyB s seen)

theorem pts_attempt : PTS M fun q : Trial => attempt q.1 q.2.1 q.2.2 := by
  have p : PTS M fun q : Trial => q.1.1 := PTS.fst.fst'
  have s : PTS M fun q : Trial => q.2.2 :: q.2.1 := PTS.cons' PTS.snd.snd' PTS.snd.fst'
  have n := (p.comp pts_posetCode).comp pts_N
  exact PTS.fst.snd'.pair (pts_lower (R := fun q : Trial => edge q.1.1 (q.2.2 :: q.2.1))
    (pts_edge (pts_up p) (pts_up s) PTS.snd.fst' PTS.snd.snd') n)

variable {d : Question → Bool} {b : ℕ → ℕ} {t : Question → ℕ}

theorem insert_time (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (fun q : Trial => insertIf d q.1 q.2.1 q.2.2) u ∧
      PolyIn u (fun q => b q.1.2 + csize q) := by
  let ask := fun q : Trial => attempt q.1 q.2.1 q.2.2
  let reply := fun q : Trial => (d (ask q),q.2)
  let scale := fun q : Trial => b q.1.2 + csize q
  have before : PTS M ask := pts_attempt
  have after : PTS M fun q : Bool × Saved × (ℕ × ℕ) =>
      if q.1 then q.2.2 :: q.2.1 else q.2.1 :=
    pts_switch PTS.fst (PTS.cons' PTS.snd.snd' PTS.snd.fst') PTS.snd.fst'
  have input : PolyIn (fun q : Trial => csize q) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have param : PolyIn (fun q : Trial => b q.1.2) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have small : SizePoly reply := SizePoly.pair (SizePoly.bool (fun q : Trial => d (ask q))) SizePoly.snd
  obtain ⟨_,prepare,hp⟩ := before.1
  obtain ⟨c,copy⟩ := M.snd (α := Poset × ℕ) (β := Saved × (ℕ × ℕ))
  obtain ⟨_,post,hr⟩ := after.1
  have queryCost := PolyIn.comp (f := ask) cost
    (param.add (PolyIn.comp (f := id) before.2 input))
  have localCost := PolyIn.comp (f := id) hp input
  have postCost := PolyIn.comp (f := reply) hr (PolyIn.comp (f := id) small input)
  exact ⟨_,M.comp (M.pair (M.comp prepare run) copy) post,
    ((localCost.add queryCost).add (PolyIn.const c)).add postCost⟩

theorem saved_size (d : Question → Bool) (q : Poset × ℕ) (xs : Saved) :
    csize (xs.foldl (insertIf d q) []) ≤ csize xs := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton xs a ih =>
    have add := csize_append xs [a]
    rw [csize_cons,csize_nil] at add
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,insertIf]
    split
    · rw [csize_cons]
      omega
    · omega

end HasseJump.Frontier.Exact.Incidence.Coded
