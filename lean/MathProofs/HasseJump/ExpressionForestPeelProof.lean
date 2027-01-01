import MathProofs.HasseJump.ExpressionForestPeelRows

/-! # Correctness of the greedy leaf order

The invariant describes exactly the new suffix, even when the scan
gets stuck. In a forest every round before exhaustion makes progress.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param

variable (p : Poset)

theorem suffix (t : ℕ) (gone : List ℕ) :
    ∃ xs : List (Fin p.code.N), (advance p)^[t] gone = gone ++ xs.map Fin.val ∧
      xs.Nodup ∧ (∀ x ∈ xs, x.val ∉ gone) ∧ Sparse (HasseAdj p.code.rel) xs ∧
      (ForestAfter (HasseAdj p.code.rel) ∅ → gone.length + t ≤ p.code.N → xs.length = t) := by
  induction t generalizing gone with
  | zero => exact ⟨[],(List.append_nil gone).symm,by simp,by simp,True.intro,fun _ _ => rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases e : choices p gone with
    | nil =>
      have step : advance p gone = gone := by simp [advance,e]
      obtain ⟨xs,eq,nd,fresh,thin,_⟩ := ih gone
      rw [step]
      refine ⟨xs,eq,nd,fresh,thin,fun h enough => ?_⟩
      exact (choices_ne_nil p gone (by omega) h e).elim
    | cons i rest =>
      have step : advance p gone = gone ++ [i] := by simp [advance,e]
      have hit : i ∈ choices p gone := by rw [e]; exact List.mem_cons_self
      rw [choices,List.mem_filter,mem_live] at hit
      obtain ⟨⟨lt,unused⟩,b⟩ := hit
      let x : Fin p.code.N := ⟨i,lt⟩
      obtain ⟨xs,eq,nd,fresh,thin,len⟩ := ih (gone ++ [i])
      have old (y) (hy : y ∈ xs) : y.val ∉ gone :=
        fun m => fresh y hy (List.mem_append.mpr (.inl m))
      have absent : x ∉ xs := fun m => fresh x m (List.mem_append.mpr (.inr List.mem_cons_self))
      refine ⟨x :: xs,?_,List.nodup_cons.mpr ⟨absent,nd⟩,?_,?_,?_⟩
      · simp [step,eq,x]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact unused
        · exact old y m
      · exact ⟨fun y hy z hz => (leaf_iff p gone x).mp b y (old y hy) z (old z hz),thin⟩
      · intro h enough
        have room : (gone ++ [i]).length + t ≤ p.code.N := by
          rw [List.length_append,List.length_cons,List.length_nil]
          omega
        rw [List.length_cons,len h room]

theorem order_nodup : (order p).Nodup := by
  obtain ⟨xs,eq,nd,_⟩ := suffix p p.code.N []
  rw [order,eq,List.nil_append]
  exact nd.map Fin.val_injective

theorem order_range (i : ℕ) (hi : i ∈ order p) : i < p.code.N := by
  obtain ⟨xs,eq,_⟩ := suffix p p.code.N []
  rw [order,eq,List.nil_append] at hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact x.isLt

theorem listed (h : passes p = true) :
    ∃ xs : List (Fin p.code.N), xs.map Fin.val = order p ∧ xs.Nodup ∧
      (∀ x, x ∈ xs) ∧ Sparse (HasseAdj p.code.rel) xs := by
  obtain ⟨xs,eq,nd,_,thin,_⟩ := suffix p p.code.N []
  rw [List.nil_append] at eq
  rw [passes,decide_eq_true_eq,order,eq,List.length_map] at h
  have full : xs.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [Finset.card_univ,Fintype.card_fin,List.toFinset_card_of_nodup nd,h])
  exact ⟨xs,eq.symm,nd,fun x => List.mem_toFinset.mp (full.symm ▸ Finset.mem_univ x),thin⟩

/-- The earliest member of any nonempty subset is a leaf of that subset. -/
private theorem first_leaf (s : Finset (Fin p.code.N)) (hs : s.Nonempty)
    (xs : List (Fin p.code.N)) (all : ∀ x ∈ s, x ∈ xs)
    (thin : Sparse (HasseAdj p.code.rel) xs) :
    ∃ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, HasseAdj p.code.rel x y → HasseAdj p.code.rel x z → y = z := by
  induction xs with
  | nil =>
    obtain ⟨x,hx⟩ := hs
    exact absurd (all x hx) (by simp)
  | cons x xs ih =>
    rw [Sparse] at thin
    by_cases hx : x ∈ s
    · have later (y) (hy : y ∈ s) (e : HasseAdj p.code.rel x y) : y ∈ xs := by
        rcases List.mem_cons.mp (all y hy) with rfl | m
        · rcases e with c | c <;> exact (c.2 _ c.1 c.1).elim
        · exact m
      exact ⟨x,hx,fun y hy z hz a b => thin.1 y (later y hy a) z (later z hz b) a b⟩
    · refine ih (fun y hy => ?_) thin.2
      exact (List.mem_cons.mp (all y hy)).resolve_left (fun e => hx (e ▸ hy))

theorem passes_iff : passes p = true ↔ ForestAfter (HasseAdj p.code.rel) ∅ := by
  constructor
  · intro h s hs _
    obtain ⟨xs,_,_,all,thin⟩ := listed p h
    exact first_leaf p s hs xs (fun x _ => all x) thin
  · intro h
    obtain ⟨xs,eq,_,_,_,len⟩ := suffix p p.code.N []
    rw [passes,decide_eq_true_eq,order,eq,List.nil_append,List.length_map]
    exact len h (by simp)

end HasseJump.Clique.Search.Woods
