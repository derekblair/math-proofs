import MathProofs.HasseJump.Program

/-!
# The number of states and the size of the tables

A code of a total preorder on `b` positions counts, for every position, the positions weakly
below it; every entry is between `1` and `b`, so there are at most `b ^ b` codes
(`length_allCodes_le`), and with the two bits per position at most `b ^ b * 4 ^ b` states
(`length_allStates_le`). Every operation of the programme produces at most one entry per state
of its universe (`length_init_le`, `length_join_le`, `length_arcStep_le`, `length_arcsFold_le`,
`length_nodeTab_le`), so every table of the programme on a schedule whose chains of ancestors
have length at most `d` has at most `(d + 1) ^ (d + 1) * 4 ^ (d + 1)` entries
(`length_store_le`).
-/

namespace HasseJump

section Bound

variable {V : Type*} [DecidableEq V]

/-! ### Counting lists -/

theorem length_filter_le_of_imp {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => le_refl _
  | a :: l, h => by
    have ih := length_filter_le_of_imp (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p a = true
    · rw [ite_eq_left hp, ite_eq_left (h a List.mem_cons_self hp), List.length_cons, List.length_cons]
      exact Nat.succ_le_succ ih
    · rw [ite_eq_right hp]
      split
      · rw [List.length_cons]; exact Nat.le_succ_of_le ih
      · exact ih

theorem sum_map_const' {α : Type*} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem getD_of_lt {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_of_ge {α : Type*} {l : List α} {i : ℕ} (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- All entries at least one. -/
def allPos (l : List ℕ) : Bool := l.all fun x => decide (1 ≤ x)

theorem length_filter_vecs_pos (b : ℕ) :
    ∀ k : ℕ, ((vecs (b + 1) k).filter allPos).length = b ^ k
  | 0 => by rfl
  | k + 1 => by
    have hi : ∀ i : ℕ, (((vecs (b + 1) k).map fun l => i :: l).filter allPos).length =
        if 1 ≤ i then b ^ k else 0 := by
      intro i
      rw [List.filter_map, List.length_map]
      have he : (allPos ∘ fun l => i :: l) = fun l => decide (1 ≤ i) && allPos l := by
        funext l; simp [allPos, List.all_cons]
      rw [he]
      by_cases h : 1 ≤ i
      · simp only [h, decide_true, Bool.true_and, ite_true]
        exact length_filter_vecs_pos b k
      · simp only [h, decide_false, Bool.false_and, ite_false]
        simp
    rw [vecs, List.filter_flatMap, List.length_flatMap, List.map_congr_left (fun i _ => hi i),
      range_succ_cons, List.map_cons, List.sum_cons, List.map_map]
    have hc : ((fun i => if 1 ≤ i then b ^ k else 0) ∘ fun x => x + 1) = fun _ => b ^ k := by
      funext x; simp
    rw [hc, sum_map_const, List.length_range, ite_eq_right (by omega), pow_succ']
    simp

theorem length_bitVecs (b : ℕ) : (bitVecs b).length = 2 ^ b := by
  rw [bitVecs, List.length_map, length_vecs]

/-- Every entry of a self-consistent code is at least one: a position is weakly below itself. -/
theorem allPos_of_selfCons {b : ℕ} {g : List ℕ} (hl : g.length = b) (h : selfCons b g = true) :
    allPos g = true := by
  rw [allPos, List.all_eq_true]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  have hpb : p < b := hl ▸ hp
  have hs : g.getD p 0 = cnt g b p := by
    have := List.all_eq_true.1 h p (List.mem_range.2 hpb)
    simpa using this
  have hmem : p ∈ (List.range b).filter fun q => g.getD q 0 ≤ g.getD p 0 :=
    List.mem_filter.2 ⟨List.mem_range.2 hpb, by simp⟩
  have hpos : 0 < cnt g b p := List.length_pos_of_mem hmem
  have hg : g.getD p 0 = g[p] := by rw [getD_of_lt _ hp]
  rw [← hg, hs]
  exact decide_eq_true hpos

/-- **At most `b ^ b` codes** of total preorders on `b` positions. -/
theorem length_allCodes_le (b : ℕ) : (allCodes b).length ≤ b ^ b := by
  rw [allCodes, ← length_filter_vecs_pos b b]
  refine length_filter_le_of_imp fun g hg h => ?_
  exact allPos_of_selfCons ((mem_vecs _ _ _).1 hg).1 h

theorem length_allStates (b : ℕ) : (allStates b).length = (allCodes b).length * 4 ^ b := by
  rw [allStates, List.length_flatMap]
  have h : ∀ g : List ℕ, ((bitVecs b).flatMap fun ib => (bitVecs b).map fun ob =>
      (⟨g, ib, ob⟩ : State)).length = 4 ^ b := by
    intro g
    rw [List.length_flatMap]
    simp only [List.length_map, length_bitVecs]
    rw [sum_map_const', length_bitVecs, ← mul_pow]
    norm_num
  rw [List.map_congr_left (fun g _ => h g), sum_map_const']

/-- **At most `b ^ b * 4 ^ b` states** on a bag of `b` positions. -/
theorem length_allStates_le (b : ℕ) : (allStates b).length ≤ b ^ b * 4 ^ b := by
  rw [length_allStates]
  exact Nat.mul_le_mul_right _ (length_allCodes_le b)

theorem one_le_self_pow (b : ℕ) : 1 ≤ b ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.one_le_pow _ _ hb

theorem bound_mono {a b : ℕ} (h : a ≤ b) : a ^ a * 4 ^ a ≤ b ^ b * 4 ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [pow_zero, one_mul]
    exact le_trans (Nat.one_le_pow _ _ (by norm_num)) (Nat.le_mul_of_pos_left _ (one_le_self_pow b))
  · exact Nat.mul_le_mul ((Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right (by omega) h))
      (Nat.pow_le_pow_right (by norm_num) h)

/-! ### One entry per state -/

theorem length_flatMap_le_one {α β : Type*} (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, (f a).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem length_cond_le_one {β : Type*} (c : Bool) (x : β) : (bif c then [x] else []).length ≤ 1 := by
  cases c <;> simp

theorem length_init_le (U : List State) : (init U).length ≤ U.length := by
  rw [init, List.length_map]
  exact List.length_filter_le _ _

theorem length_join_le (U : List State) (T T' : Table) : (join U T T').length ≤ U.length :=
  length_flatMap_le_one _ _ fun _ _ => length_cond_le_one _ _

theorem length_arcStep_le (U : List State) (pa pb : ℕ) (T : Table) :
    (arcStep U pa pb T).length ≤ U.length :=
  length_flatMap_le_one _ _ fun _ _ => length_cond_le_one _ _

theorem length_forgetTab (T : Table) : (forgetTab T).length = T.length := by
  rw [forgetTab, List.length_map]

theorem length_foldl_le {α β : Type*} (f : List β → α → List β) (K : ℕ)
    (hf : ∀ T a, T.length ≤ K → (f T a).length ≤ K) :
    ∀ (l : List α) (T : List β), T.length ≤ K → (l.foldl f T).length ≤ K
  | [], _, h => h
  | a :: l, T, h => length_foldl_le f K hf l (f T a) (hf T a h)

omit [DecidableEq V] in
theorem length_arcsFold_le (U : List State) (cov : V → V → Bool) (B : List V) (v : V) (T : Table)
    (hT : T.length ≤ U.length) : (arcsFold U cov B v T).length ≤ U.length := by
  refine length_foldl_le _ _ (fun T k hT => ?_) _ _ hT
  cases cov v (B.getD k v)
  · cases cov (B.getD k v) v
    · exact hT
    · exact length_arcStep_le _ _ _ _
  · exact length_arcStep_le _ _ _ _

omit [DecidableEq V] in
/-- The table of a vertex with `a` ancestors has at most one entry per state on its bag. -/
theorem length_nodeTab_le (U : ℕ → List State) (cov : V → V → Bool) (a : List V) (v : V)
    (cs : List Table) : (nodeTab U cov a v cs).length ≤ (U (a.length + 1)).length := by
  refine length_arcsFold_le _ _ _ _ _ ?_
  exact length_foldl_le _ _ (fun T Tc _ => length_join_le _ _ _) _ _ (length_init_le _)

/-- **The size of the tables.** On a schedule whose chains of ancestors have length at most `d`,
every table of the programme has at most `(d + 1) ^ (d + 1) * 4 ^ (d + 1)` entries. -/
theorem length_store_le (cov : V → V → Bool) (v0 : V) (S : Schedule V) (d : ℕ)
    (hd : ∀ p ∈ S, p.2.length ≤ d) :
    ∀ T ∈ store allStates cov v0 S, T.length ≤ (d + 1) ^ (d + 1) * 4 ^ (d + 1) := by
  set K := (d + 1) ^ (d + 1) * 4 ^ (d + 1)
  have key : ∀ (l : List ℕ) (st : List Table), (∀ T ∈ st, T.length ≤ K) →
      ∀ T ∈ l.foldl (fun st i =>
        let p := S.getD i (v0, [])
        let kids := (List.range i).filter fun j => isChild v0 S j i
        st ++ [nodeTab allStates cov p.2 p.1 (kids.map fun j => st.getD j [])]) st,
        T.length ≤ K := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons i l ih =>
      intro st h
      refine ih _ fun T hT => ?_
      rcases List.mem_append.1 hT with hT | hT
      · exact h T hT
      · rw [List.mem_singleton] at hT
        subst hT
        refine le_trans (length_nodeTab_le _ _ _ _ _) (le_trans (length_allStates_le _)
          (bound_mono ?_))
        have : (S.getD i (v0, [])).2.length ≤ d := by
          by_cases hi : i < S.length
          · rw [getD_of_lt _ hi]
            exact hd _ (List.getElem_mem hi)
          · rw [getD_of_ge _ (by omega)]
            exact Nat.zero_le _
        omega
  exact key _ [] (fun T hT => absurd hT List.not_mem_nil)

end Bound

end HasseJump
