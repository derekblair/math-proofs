import MathProofs.HasseJump.BagAtomWriter

/-! # Covering all edges incident to an inseparable set

The cover can use vertices outside the set. Edges leaving the set
still count. This distinguishes a local guarantee from a cover of
the induced graph alone. No cover is supplied to the machine.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param Finset Transfer.Traversal

variable (P : Poset)

def Covers (B C : Finset (Fin P.code.N)) : Prop :=
  ∀ x ∈ B, ∀ y, HasseAdj P.code.rel x y → x ∈ C ∨ y ∈ C

def Bounded (q : ℕ) : Prop :=
  ∀ B, Together P B → ∃ C, Covers P B C ∧ C.card ≤ q

noncomputable def number := sInf {q | Bounded P q}

theorem spec : Bounded P (number P) := by
  refine csInf_mem (s := {q | Bounded P q}) ⟨P.code.N,fun _ _ => ⟨univ,?_,?_⟩⟩
  · exact fun x _ _ _ => .inl (mem_univ x)
  · simp

theorem number_le {q : ℕ} (h : Bounded P q) : number P ≤ q :=
  Nat.sInf_le (s := {q | Bounded P q}) h

theorem le_order : number P ≤ P.code.N := by
  refine number_le P fun _ _ => ⟨univ,fun x _ _ _ => .inl (mem_univ x),?_⟩
  simp

theorem le_component : number P ≤ Pairs.coverNumber P := by
  refine number_le P fun B area => ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨a,ma⟩
  · exact ⟨∅,by simp [Covers],by simp⟩
  obtain ⟨C,cover,sz⟩ := Pairs.cover_spec P (Blocks.label P a.val)
  refine ⟨C,fun x mx => cover x ((Blocks.mem_group _ _ _).mpr ?_),sz⟩
  have empty : [] ∈ cuts P :=
    List.mem_filter.mpr ⟨Slices.rows_mem _ _ _ (by simp) (by simp),rfl⟩
  have eq : Slices.step P [] = Blocks.step P := by
    funext i j
    simp [Slices.step,Blocks.step]
  have same := area [] empty x mx (by simp) a ma (by simp)
  unfold Slices.label Slices.reached at same
  rw [eq] at same
  exact same

theorem largest_bound (L : ℕ) :
    largest P L ≤ number P + number P * number P * L := by
  refine (size_iff P L _).mpr fun B area keep => ?_
  obtain ⟨C,h,sz⟩ := spec P B area
  let small := fun p : Fin P.code.N × Fin P.code.N =>
    if (Pairs.common P p.1 p.2).card ≤ L then Pairs.common P p.1 p.2 else ∅
  have sub : B ⊆ C ∪ (C ×ˢ C).biUnion small := by
    intro x hx
    by_cases inC : x ∈ C
    · exact mem_union_left _ inC
    apply mem_union_right
    by_contra out
    refine keep x hx ((Pairs.leaf_iff P L x).mpr ?_)
    intro y z xy xz
    by_contra! few
    have mem : (y,z) ∈ C ×ˢ C := mem_product.mpr
      ⟨(h x hx y xy).resolve_left inC,(h x hx z xz).resolve_left inC⟩
    refine out (mem_biUnion.mpr ⟨(y,z),mem,?_⟩)
    change x ∈ (if (Pairs.common P y z).card ≤ L then Pairs.common P y z else ∅)
    rw [if_pos few]
    exact (Pairs.mem_common P x y z).mpr ⟨Or.symm xy,Or.symm xz⟩
  have cap : ∀ p ∈ C ×ˢ C, (small p).card ≤ L := by
    intro p _
    unfold small
    split
    · assumption
    · simp
  have total := card_biUnion_le_card_mul _ _ _ cap
  rw [card_product] at total
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add sz
    (total.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul sz sz)))))

theorem base_bound (b : ℕ) (pos : 1 ≤ b) (cap : number P ≤ b) :
    population P+2 ≤ (treewidth (HasseAdj P.code.rel)+6)*(b*b) := by
  let w := treewidth (HasseAdj P.code.rel)
  have s : b ≤ b*b := Nat.le_mul_of_pos_right b pos
  have sz : population P ≤ b + b*b*w := (largest_bound P w).trans
    (Nat.add_le_add cap (Nat.mul_le_mul_right w (Nat.mul_le_mul cap cap)))
  change population P+2 ≤ (w+6)*(b*b)
  rw [Nat.add_mul,Nat.mul_comm w]
  omega

theorem active_of_bound (d : ℕ)
    (h : number P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    active (d+1) P = true := by
  let t := guess P.code
  let w := treewidth (HasseAdj P.code.rel)
  let b := universeIndex t + 4
  have upper : w ≤ 5*(t+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have big : w+6 ≤ b := by unfold b universeIndex; omega
  have pos : 0 < b := by omega
  have base : population P + 2 ≤ b^(2*d+1) := by
    rw [pow_succ',Nat.mul_comm 2 d,pow_mul,sq]
    exact (base_bound P (b^d) (Nat.one_le_pow _ _ pos)
      (h.trans (Nat.pow_le_pow_left big _))).trans (Nat.mul_le_mul_right _ big)
  have step : demand P ≤ Q (universeIndex t)^(d+1) := by
    change (population P+2)^(w+1) ≤ _
    refine (Nat.pow_le_pow_left base _).trans ?_
    rw [Q,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right pos
    calc
      _ ≤ (2*(d+1))*(w+1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2*(w+1))*(d+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold universeIndex; omega)
  exact (active_iff _ _).mpr (step.trans
    (Nat.pow_le_pow_left ((Nat.le_add_right _ P.code.N).trans (Nat.le_succ _)) _))

theorem exact_range (K d : ℕ)
    (h : treewidth (HasseAdj P.code.rel) ≤ K ∨
      number P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (guarded K (d+1) P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K (d+1) P).2.2.2.length = 2*P.code.N+1 := by
  rcases h with low | small
  · exact Atoms.exact_range K d P (.inl low)
  exact guarded_exact K (d+1) P (.inl (active_of_bound P d small))

end HasseJump.Frontier.Exact.Atoms.Incident
