import MathProofs.HasseJump.Transfer

/-! # Greedy packing of sets of size at most four

A selected row contributes at most four indices and must meet every
hitting set in an index that no earlier selected row used. Repeated
indices within a row are allowed.
-/

namespace HasseJump.PairProjection.Intrinsic
open HasseTreedepth Param Finset

private def addRow (xs row : List ℕ) :=
  bif row.any (fun i => decide (i ∈ xs)) then xs else row ++ xs

def pack (rows : List (List ℕ)) := rows.foldl addRow []

private theorem step (rows : List (List ℕ)) (r : List ℕ) :
    pack (rows ++ [r]) = addRow (pack rows) r := by
  simp only [pack,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem pack_hits (rows : List (List ℕ)) (ne : ∀ row ∈ rows, row ≠ []) :
    ∀ row ∈ rows, ∃ i ∈ row, i ∈ pack rows := by
  induction rows using List.reverseRecOn with
  | nil => simp
  | append_singleton rows r ih =>
    have old := ih (fun row h => ne row (List.mem_append_left _ h))
    have keep : ∀ i ∈ pack rows, i ∈ pack (rows ++ [r]) := by
      intro i hi
      rw [step,addRow]
      cases r.any (fun j => decide (j ∈ pack rows)) <;> simp [hi]
    intro row h
    rcases List.mem_append.mp h with m | m
    · obtain ⟨i,hi,found⟩ := old row m
      exact ⟨i,hi,keep i found⟩
    have eq := List.mem_singleton.mp m
    subst row
    by_cases hit : r.any (fun i => decide (i ∈ pack rows)) = true
    · obtain ⟨i,hi,found⟩ := List.any_eq_true.mp hit
      exact ⟨i,hi,keep i (of_decide_eq_true found)⟩
    rw [step,addRow,Bool.eq_false_iff.mpr hit,Bool.cond_false]
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil r (ne r (by simp))
    exact ⟨i,hi,List.mem_append_left _ hi⟩

theorem pack_bound (rows : List (List ℕ)) (T : Finset ℕ)
    (short : ∀ row ∈ rows, row.length ≤ 4)
    (hit : ∀ row ∈ rows, ∃ i ∈ row, i ∈ T) :
    (pack rows).length ≤ 4 * T.card := by
  suffices (pack rows).length ≤ 4 * ((pack rows).toFinset ∩ T).card from
    this.trans (Nat.mul_le_mul_left 4 (card_le_card inter_subset_right))
  induction rows using List.reverseRecOn with
  | nil => simp [pack]
  | append_singleton rows r ih =>
    have prev := ih (fun row h => short row (List.mem_append_left _ h))
      (fun row h => hit row (List.mem_append_left _ h))
    rw [step,addRow]
    cases h : r.any (fun i => decide (i ∈ pack rows)) with
    | true => exact prev
    | false =>
      rw [Bool.cond_false,List.length_append]
      obtain ⟨i,hi,it⟩ := hit r (by simp)
      have fresh : i ∉ pack rows := fun m =>
        Bool.noConfusion (h.symm.trans (List.any_eq_true.mpr ⟨i,hi,decide_eq_true m⟩))
      have gain : ((pack rows).toFinset ∩ T).card < ((r ++ pack rows).toFinset ∩ T).card := by
        refine card_lt_card ⟨?_,?_⟩
        · intro j hj
          obtain ⟨m,t⟩ := mem_inter.mp hj
          exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp m)),t⟩
        · intro rev
          have mem := rev (mem_inter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_append_left _ hi),it⟩)
          exact fresh (List.mem_toFinset.mp (mem_inter.mp mem).1)
      have := short r (by simp)
      omega

private theorem space (rows : List (List ℕ)) : csize (pack rows) ≤ csize rows := by
  induction rows using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton rows r ih =>
    have h := csize_append rows [r]
    rw [csize_cons,csize_nil] at h
    rw [step,addRow]
    have := csize_append r (pack rows)
    cases r.any (fun i => decide (i ∈ pack rows)) with
    | true => rw [Bool.cond_true]; omega
    | false => rw [Bool.cond_false]; omega

theorem pts_pack {M : CostModel} : PTS M pack := by
  let Q := Unit × List ℕ × List ℕ
  have seen : PTS M fun q : Q × ℕ => decide (q.2 ∈ q.1.2.1) :=
    Frontier.Transfer.pts_member PTS.fst.snd'.fst' PTS.snd
  have op : PTS M fun q : Q => addRow q.2.1 q.2.2 :=
    PTS.cond' (pts_anyB PTS.snd.snd' seen) PTS.snd.fst'
      (PTS.append' PTS.snd.snd' PTS.snd.fst')
  refine pts_foldl_gen op (PTS.const ()) (PTS.const []) PTS.ident PolyIn.self ?_
  intro rows i _
  have h := csize_append (rows.take i) (rows.drop i)
  rw [List.take_append_drop] at h
  have := one_le_csize (rows.drop i)
  exact (space (rows.take i)).trans (by omega)

end HasseJump.PairProjection.Intrinsic
