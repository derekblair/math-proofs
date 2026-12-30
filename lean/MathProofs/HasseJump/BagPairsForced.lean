import MathProofs.HasseJump.BagPairsRows

/-! # Large common neighborhoods force an interface into one bag

A common neighbor below the first endpoint acts as a witness for the
second endpoint all the way up to it. The diagonal test ensures the
vertices to be moved are independent.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset

variable {P : Poset} [DecidableRel (HasseAdj P.code.rel)]
  {r : Fin P.code.N → Fin P.code.N → Bool} {k L : ℕ}

theorem via_common (h : Frontier.Valid (HasseAdj P.code.rel) r k)
    {a b : Fin P.code.N} (many : k < (common P a b).card) :
    ∃ z, r z a ∧ HasseAdj P.code.rel z b := by
  by_contra no
  have absent : a ∉ common P a b := by
    intro m
    exact no ⟨a,h.1 a,Or.symm ((mem_common P a a b).mp m).2⟩
  have sub : insert a (common P a b) ⊆ bag (HasseAdj P.code.rel) r a := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (Frontier.mem _ _ _ _).mpr ⟨h.1 _,.inl rfl⟩
    obtain ⟨az,bz⟩ := (mem_common P z a b).mp hz
    have up := (h.2.2.2.2.1 a z az).resolve_right (fun za => no ⟨z,za,Or.symm bz⟩)
    exact (Frontier.mem _ _ _ _).mpr ⟨up,.inr ⟨a,h.1 a,.inl az⟩⟩
  have size := (card_le_card sub).trans (h.2.2.2.2.2 a)
  rw [card_insert_of_notMem absent] at size
  exact many.not_ge (Nat.le_of_succ_le_succ size)

/-- The strict order matters only to exclude self-loops below. -/
theorem leaf_small (h : Frontier.Valid (HasseAdj P.code.rel) r k) (le : k ≤ L)
    {x : Fin P.code.N} (leaf : Leaf P L x) : (common P x x).card ≤ k := by
  let A := insert x (common P x x)
  have through (a : Fin P.code.N) (ha : a ∈ A) (b : Fin P.code.N) (hb : b ∈ A)
      (ne : a ≠ b) : ∃ z, r z a ∧ HasseAdj P.code.rel z b := by
    rcases mem_insert.mp ha with rfl | ma
    · rcases mem_insert.mp hb with rfl | mb
      · exact (ne rfl).elim
      exact ⟨_,h.1 _,((mem_common _ _ _ _).mp mb).1⟩
    have xa := ((mem_common _ _ _ _).mp ma).1
    rcases mem_insert.mp hb with rfl | mb
    · exact ⟨_,h.1 _,Or.symm xa⟩
    exact via_common h (le.trans_lt ((leaf_iff P L x).mp leaf a b xa
      ((mem_common _ _ _ _).mp mb).1))
  obtain ⟨a,ha,lo⟩ := exists_min_image A (fun v => (below r v).card) ⟨x,mem_insert_self _ _⟩
  have sub : A ⊆ bag (HasseAdj P.code.rel) r a := by
    intro b hb
    by_cases eq : a = b
    · subst b
      exact (Frontier.mem _ _ _ _).mpr ⟨h.1 _,.inl rfl⟩
    obtain ⟨z,za,zb⟩ := through a ha b hb eq
    have cmp : r a b ∨ r b a := by
      rcases h.2.2.2.2.1 z b zb with up | down
      · exact h.2.2.2.1 z a b za up
      exact .inr (h.2.1 b z a down za)
    have ab := cmp.resolve_right (fun ba => (lo b hb).not_gt (below_strict _ r h ba (Ne.symm eq)))
    exact (Frontier.mem _ _ _ _).mpr ⟨ab,.inr ⟨z,za,.inl zb⟩⟩
  have out : x ∉ common P x x := by
    intro m
    have xx := ((mem_common _ _ _ _).mp m).1
    exact P.isPoset.irrefl x (xx.elim (fun e => e.1) (fun e => e.1))
  have size := (card_le_card sub).trans (h.2.2.2.2.2 a)
  change (insert x (common P x x)).card ≤ k+1 at size
  rw [card_insert_of_notMem out] at size
  exact Nat.le_of_succ_le_succ size

theorem independent (h : Frontier.Valid (HasseAdj P.code.rel) r k) (le : k ≤ L)
    {x y : Fin P.code.N} (leaf : Leaf P L x) (adj : HasseAdj P.code.rel x y) :
    ¬ Leaf P L y := by
  intro other
  have many := (leaf_iff P L y).mp other x x (Or.symm adj) (Or.symm adj)
  exact many.not_ge ((leaf_small h le leaf).trans le)

end HasseJump.Frontier.Exact.Pairs
