import MathProofs.HasseJump.Certificate

/-! # Polynomial validation on coded schedules -/
namespace HasseJump.Certificate
open HasseTreedepth Param
variable {M : CostModel} {A : Type} [Code A]

def seek (x : ℕ) (s : ℕ × Bool) (y : ℕ) :=
  (bif s.2 || decide (x = y) then s.1 else s.1 + 1, s.2 || decide (x = y))

private theorem seek_eq (x : ℕ) (l : List ℕ) :
    l.foldl (seek x) (0,false) = (l.idxOf x, decide (x ∈ l)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append,ih,List.idxOf_append]
    by_cases h : x ∈ l
    · simp [seek,h]
    · rw [List.idxOf_eq_length_iff.mpr h]
      by_cases e : x = a
      · subst a; simp [seek,h]
      · simp [seek,h,e,Nat.add_comm]

theorem pts_idx {L : A → List ℕ} {X : A → ℕ} (hl : PTS M L) (hx : PTS M X) :
    PTS M fun a => (L a).idxOf (X a) := by
  have step : PTS M fun q : ℕ × (ℕ × Bool) × ℕ => seek q.1 q.2.1 q.2.2 :=
    (PTS.cond' (PTS.snd.fst'.snd'.or' (PTS.eq' PTS.fst PTS.snd.snd')) PTS.snd.fst'.fst'
      (PTS.snd.fst'.fst'.add (PTS.const 1))).pair
      (PTS.snd.fst'.snd'.or' (PTS.eq' PTS.fst PTS.snd.snd'))
  have loop := pts_foldl_gen step hx (PTS.const (0,false)) hl (hl.2.add (PolyIn.const 4))
  have b : ∀ a, ∀ k ≤ (L a).length,
      csize (((L a).take k).foldl (seek (X a)) (0,false)) ≤ csize (L a) + 4 := by
    intro a k hk
    rw [seek_eq,csize_prod,csize_nat]
    have h := List.idxOf_le_length (a := X a) (l := (L a).take k)
    rw [List.length_take] at h
    have := length_le_csize (L a)
    have := csize_bool_le (decide (X a ∈ (L a).take k))
    omega
  exact (loop b).fst'.of_eq fun a => (congrArg Prod.fst (seek_eq (X a) (L a))).symm

theorem pts_scan {R : A → List ℕ} {L : A → List ℕ} (hr : PTS M R) (hl : PTS M L) :
    PTS M fun a => (L a).foldl (scan (R a)) (0,true) := by
  have step : PTS M fun q : List ℕ × (ℕ × Bool) × ℕ => scan q.1 q.2.1 q.2.2 :=
    (PTS.snd.snd'.add (PTS.const 1)).pair (PTS.snd.fst'.snd'.and'
      (PTS.eq' (PTS.getD' PTS.fst PTS.snd.snd' 0) PTS.snd.fst'.fst'))
  apply pts_foldl_gen step hr (PTS.const (0,true)) hl (hl.2.add (PolyIn.const 5))
  intro a k _
  have bound (l : List ℕ) (h : ∀ x ∈ l, csize x ≤ csize (L a)) :
      csize (l.foldl (scan (R a)) (0,true)) ≤ csize (L a) + 5 := by
    induction l using List.reverseRecOn with
    | nil => rw [List.foldl_nil,csize_prod,csize_nat]; have := csize_bool_le true; omega
    | append_singleton l x _ =>
      have hx := h x (by simp)
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,scan,csize_prod,csize_nat]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ hx) (csize_bool_le _)) 1
        |>.trans (by omega)
  exact bound _ fun _ h => csize_le_of_mem (List.mem_of_mem_take h)

theorem pts_has {S : A → Schedule ℕ} {X Y : A → ℕ} (hs : PTS M S)
    (hx : PTS M X) (hy : PTS M Y) : PTS M fun a => has (S a) (X a) (Y a) :=
  (PTS.eq' hy hx).or' (pts_anyB hs ((PTS.eq' PTS.snd.fst' (pts_up hx)).and'
    (pts_anyB PTS.snd.snd' (PTS.eq' PTS.snd (pts_up (pts_up hy))))))

theorem pts_test : PTS M test := by
  have l : PTS M fun q : Input => List.range q.1.N := PTS.range' (PTS.fst.comp pts_N)
  have s : PTS M fun q : Input => q.2.2 := PTS.snd.snd'
  have nm : PTS M fun q : Input => names q.2.2 := PTS.map₂ s PTS.snd.fst'
  have one : PTS M fun q : Input × ℕ => once q.1.2.2 q.2 :=
    PTS.eq' (PTS.length' (PTS.filter₂ (pts_up nm) (PTS.eq' PTS.snd PTS.fst.snd'))) (PTS.const 1)
  have u : PTS M fun q : Input × (ℕ × List ℕ) =>
      q.2.2.foldl (scan q.1.2.1) (0,true) := pts_scan PTS.fst.snd'.fst' PTS.snd.snd'
  have ch : PTS M fun q : Input × (ℕ × List ℕ) => chain q.1.2.1 q.2.1 q.2.2 :=
    u.snd'.and' (PTS.eq' (PTS.getD' PTS.fst.snd'.fst' PTS.snd.fst' 0) u.fst')
  have row : PTS M fun q : Input => rows q.2.1 q.2.2 :=
    pts_allB s (ch.and' (pts_allB PTS.snd.snd' (PTS.lt'
      (pts_idx (pts_up (pts_up nm)) PTS.fst.snd'.fst') (pts_idx (pts_up (pts_up nm)) PTS.snd))))
  have c : PTS M fun q : (Input × ℕ) × ℕ => entry (coverRows q.1.1.1) q.1.2 q.2 :=
    pts_entry (PTS.fst.fst'.fst'.comp pts_coverRows) PTS.fst.snd' PTS.snd
  exact ((pts_allB l one).and' row).and' (pts_allB l (pts_allB (pts_up l)
    ((c.not'.or' (pts_has (pts_up (pts_up s)) PTS.fst.snd' PTS.snd)).or'
       (pts_has (pts_up (pts_up s)) PTS.snd PTS.fst.snd'))))
end HasseJump.Certificate
