import MathProofs.HasseJump.ExpressionKey

/-! # One level of candidate expressions and shortest successful choice -/

namespace HasseJump.Clique.Search
open Term

variable {V K : Type}

abbrev Bank (V K : Type) := List (Term V K)

def pool (xs : List V) (ks : List K) (b : Bank V K) : Bank V K :=
  let triples := (ks ×ˢ ks) ×ˢ b
  (((ks.map Term.empty ++ (xs ×ˢ ks).map (fun p => leaf p.1 p.2)) ++
    triples.map (fun p => paint p.1.1 p.1.2 p.2)) ++
    triples.map (fun p => link p.1.1 p.1.2 p.2)) ++
    (b ×ˢ b).map (fun p => fork p.1 p.2)

def trials (n k m : ℕ) := k + n*k + k*k*m + k*k*m + m*m

theorem pool_length (xs : List V) (ks : List K) (b : Bank V K) :
    (pool xs ks b).length = trials xs.length ks.length b.length := by
  simp only [pool,List.length_append,List.length_map,List.length_product,trials]

variable {xs : List V} {ks : List K} {b : Bank V K} {l r t u : Term V K} {x : V} {i j : K}

theorem pool_empty (hi : i ∈ ks) : Term.empty i ∈ pool xs ks b := by
  simp only [pool,List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩))))

theorem pool_leaf (hx : x ∈ xs) (hi : i ∈ ks) : leaf x i ∈ pool xs ks b := by
  simp only [pool,List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨(x,i),List.mem_product.mpr ⟨hx,hi⟩,rfl⟩))))

theorem pool_paint (hi : i ∈ ks) (hj : j ∈ ks) (m : t ∈ b) : paint i j t ∈ pool xs ks b := by
  simp only [pool,List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr
    ⟨((i,j),t),List.mem_product.mpr ⟨List.mem_product.mpr ⟨hi,hj⟩,m⟩,rfl⟩)))

theorem pool_link (hi : i ∈ ks) (hj : j ∈ ks) (m : t ∈ b) : link i j t ∈ pool xs ks b := by
  simp only [pool,List.mem_append]
  exact .inl (.inr (List.mem_map.mpr
    ⟨((i,j),t),List.mem_product.mpr ⟨List.mem_product.mpr ⟨hi,hj⟩,m⟩,rfl⟩))

theorem pool_fork (hl : l ∈ b) (hr : r ∈ b) : fork l r ∈ pool xs ks b := by
  simp only [pool,List.mem_append]
  exact .inr (List.mem_map.mpr ⟨(l,r),List.mem_product.mpr ⟨hl,hr⟩,rfl⟩)

/-- Prefer the first candidate in case of a tie. -/
def best : Bank V K → Option (Term V K)
  | [] => none
  | t :: ts =>
    match best ts with
    | none => some t
    | some u => if t.nodes ≤ u.nodes then some t else some u

private theorem best_spec (ts : Bank V K) :
    match best ts with
    | none => ts = []
    | some v => v ∈ ts ∧ ∀ a ∈ ts, v.nodes ≤ a.nodes := by
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    rw [best]
    cases h : best ts with
    | none =>
      rw [h] at ih
      change ts = [] at ih
      subst ts
      simp
    | some y =>
      rw [h] at ih
      change y ∈ ts ∧ ∀ a ∈ ts, y.nodes ≤ a.nodes at ih
      by_cases e : x.nodes ≤ y.nodes
      · simp only [if_pos e]
        exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr
          ⟨le_rfl,fun a ha => e.trans (ih.2 a ha)⟩⟩
      · simp only [if_neg e]
        exact ⟨List.mem_cons_of_mem _ ih.1,List.forall_mem_cons.mpr
          ⟨(lt_of_not_ge e).le,ih.2⟩⟩

theorem best_some (e : best b = some u) : u ∈ b ∧ ∀ t ∈ b, u.nodes ≤ t.nodes := by
  have h := best_spec b
  rw [e] at h
  exact h

theorem best_le (m : t ∈ b) : ∃ u, best b = some u ∧ u.nodes ≤ t.nodes := by
  cases e : best b with
  | none =>
    have h := best_spec b
    rw [e] at h
    change b = [] at h
    simp [h] at m
  | some u => exact ⟨u,rfl,(best_some e).2 _ m⟩

end HasseJump.Clique.Search
