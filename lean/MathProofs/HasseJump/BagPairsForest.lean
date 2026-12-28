import MathProofs.HasseJump.BagPairsForced

/-! # Simultaneously moving the omitted vertices to leaves

Keep the original ancestor comparisons on the retained vertices.
Above an omitted vertex put precisely the retained ancestors of its
neighbors. The replacement is used only for completeness.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset

variable {P : Poset} [DecidableRel (HasseAdj P.code.rel)]
  {r : Fin P.code.N → Fin P.code.N → Bool} {k L : ℕ}

private theorem chain (h : Frontier.Valid (HasseAdj P.code.rel) r k) (le : k ≤ L)
    {x a b : Fin P.code.N} (leaf : Leaf P L x)
    (u : HasseAdj P.code.rel x a) (v : HasseAdj P.code.rel x b) :
    r a b ∨ r b a := by
  obtain ⟨z,za,zb⟩ := via_common h (le.trans_lt ((leaf_iff P L x).mp leaf a b u v))
  rcases h.2.2.2.2.1 z b zb with up | down
  · exact h.2.2.2.1 z a b za up
  exact .inr (h.2.1 b z a down za)

theorem move (h : Frontier.Valid (HasseAdj P.code.rel) r k) (le : k ≤ L) :
    ∃ s : Fin P.code.N → Fin P.code.N → Bool, Frontier.Valid (HasseAdj P.code.rel) s k ∧
      ∀ x y, s x y → Leaf P L y → x = y := by
  classical
  let reach := fun x y => ∃ z, HasseAdj P.code.rel x z ∧ r z y
  let s := fun x y : Fin P.code.N => decide (x = y ∨ ¬ Leaf P L y ∧
    ((¬ Leaf P L x ∧ r x y) ∨ (Leaf P L x ∧ reach x y)))
  have iffS (x y) : s x y ↔ x = y ∨ ¬ Leaf P L y ∧
      ((¬ Leaf P L x ∧ r x y) ∨ (Leaf P L x ∧ reach x y)) := by simp only [s,decide_eq_true_eq]
  have bottom (x y) (xy : s x y) (leaf : Leaf P L y) : x = y :=
    ((iffS x y).mp xy).resolve_right (fun w => w.1 leaf)
  have old (x y) (nx : ¬ Leaf P L x) (xy : s x y) : r x y := by
    rcases (iffS x y).mp xy with rfl | ⟨_,w⟩
    · exact h.1 _
    exact (w.resolve_right (fun u => nx u.1)).2
  have stay (x y) (nx : ¬ Leaf P L x) (ny : ¬ Leaf P L y) (xy : r x y) : s x y :=
    (iffS x y).mpr (.inr ⟨ny,.inl ⟨nx,xy⟩⟩)
  have attach (x y) (leaf : Leaf P L x) (e : HasseAdj P.code.rel x y) : s x y :=
    (iffS x y).mpr (.inr ⟨independent h le leaf e,.inr ⟨leaf,y,e,h.1 _⟩⟩)
  refine ⟨s,⟨fun x => (iffS x x).mpr (.inl rfl),?_,?_,?_,?_,?_⟩,bottom⟩
  · intro x y z xy yz
    rcases (iffS x y).mp xy with rfl | ⟨ny,fromX⟩
    · exact yz
    have up := old y z ny yz
    rcases (iffS y z).mp yz with rfl | ⟨nz,_⟩
    · exact xy
    rcases fromX with ⟨nx,a⟩ | ⟨leaf,t,e,ty⟩
    · exact stay _ _ nx nz (h.2.1 _ _ _ a up)
    exact (iffS x z).mpr (.inr ⟨nz,.inr ⟨leaf,t,e,h.2.1 _ _ _ ty up⟩⟩)
  · intro x y xy yx
    by_cases a : Leaf P L x
    · exact (bottom _ _ yx a).symm
    by_cases b : Leaf P L y
    · exact bottom _ _ xy b
    exact h.2.2.1 x y (old _ _ a xy) (old _ _ b yx)
  · intro x y z xy xz
    rcases (iffS x y).mp xy with rfl | ⟨ny,ay⟩
    · exact .inl xz
    rcases (iffS x z).mp xz with rfl | ⟨nz,az⟩
    · exact .inr xy
    refine Or.imp (stay y z ny nz) (stay z y nz ny) ?_
    by_cases nx : Leaf P L x
    · obtain ⟨_,a,ea,ua⟩ := ay.resolve_left (fun w => w.1 nx)
      obtain ⟨_,b,eb,ub⟩ := az.resolve_left (fun w => w.1 nx)
      rcases chain h le nx ea eb with ab | ba
      · exact h.2.2.2.1 a y z ua (h.2.1 a b z ab ub)
      exact h.2.2.2.1 b y z (h.2.1 b a y ba ua) ub
    exact h.2.2.2.1 x y z (old _ _ nx xy) (old _ _ nx xz)
  · intro x y e
    by_cases a : Leaf P L x
    · exact .inl (attach x y a e)
    by_cases b : Leaf P L y
    · exact .inr (attach y x b (Or.symm e))
    exact (h.2.2.2.2.1 x y e).imp (stay _ _ a b) (stay _ _ b a)
  · intro x
    by_cases nx : Leaf P L x
    · have sub : bag (HasseAdj P.code.rel) s x ⊆ insert x (common P x x) := by
        intro y hy
        rcases ((Frontier.mem _ _ _ _).mp hy).2 with rfl | ⟨z,zx,e⟩
        · exact mem_insert_self _ _
        have eq := bottom z x zx nx
        subst z
        have a := e.elim id Or.symm
        exact mem_insert_of_mem ((mem_common P y x x).mpr ⟨a,a⟩)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans
        (Nat.succ_le_succ (leaf_small h le nx)))
    refine (card_le_card ?_).trans (h.2.2.2.2.2 x)
    intro y hy
    obtain ⟨xy,w⟩ := (Frontier.mem _ _ _ _).mp hy
    refine (Frontier.mem _ _ _ _).mpr ⟨old _ _ nx xy,?_⟩
    rcases w with rfl | ⟨z,zx,e⟩
    · exact .inl rfl
    by_cases leaf : Leaf P L z
    · have ne : z ≠ x := fun eq => nx (eq ▸ leaf)
      have step := ((iffS z x).mp zx).resolve_left ne
      obtain ⟨_,a,za,ax⟩ := step.2.resolve_left (fun t => t.1 leaf)
      obtain ⟨u,ua,uy⟩ := via_common h (le.trans_lt ((leaf_iff P L z).mp leaf a y za
        (e.elim id Or.symm)))
      exact .inr ⟨u,h.2.1 _ _ _ ua ax,.inl uy⟩
    exact .inr ⟨z,old _ _ leaf zx,e⟩

end HasseJump.Frontier.Exact.Pairs
