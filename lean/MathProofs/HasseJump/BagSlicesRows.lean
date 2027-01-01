import MathProofs.HasseJump.BagBlocksRows

/-! # Components after deleting a boundary

Keep all vertex numbers and put a loop at every vertex. A deleted
vertex then forms a singleton, which the interior filters omit.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Finset Relation

variable (P : Poset)

def step (b : List ℕ) (i j : ℕ) :=
  let g := coverRows P.code
  decide (i = j) || ((!decide (i ∈ b) && !decide (j ∈ b)) &&
    (entry g i j || entry g j i))

def reached (b : List ℕ) (i : ℕ) :=
  (List.range P.code.N).filter (StrictPath.cell (step P b) P.code.N i)

def label (b : List ℕ) (i : ℕ) := maxList (reached P b i)

variable (B : Finset (Fin P.code.N))

def names := (row B).map Fin.val

theorem names_mem (x : Fin P.code.N) : x.val ∈ names P B ↔ x ∈ B := by
  rw [names]
  simp only [List.mem_map,Fin.val_inj,exists_eq_right]
  rw [← List.mem_toFinset,row_set]

def tag (x : Fin P.code.N) := label P (names P B) x.val

def link (x y : Fin P.code.N) : Prop :=
  x = y ∨ (x ∉ B ∧ y ∉ B) ∧ HasseAdj P.code.rel x y

theorem reached_iff (x y : Fin P.code.N) :
    y.val ∈ reached P (names P B) x.val ↔ TransGen (link P B) x y := by
  have same : (fun a b : Fin P.code.N => step P (names P B) a.val b.val = true) =
      link P B := by
    funext a b
    apply propext
    simp only [link,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,Fin.val_inj,names_mem,entry_coverRows,
      coversB_eq_true,HasseAdj]
  rw [reached,List.mem_filter,List.mem_range,and_iff_right y.isLt]
  change (StrictPath.matrix (step P (names P B)) P.code.N).rel x y ↔ _
  rw [StrictPath.matrix_rel,same]

theorem tag_mem (x : Fin P.code.N) : tag P B x ∈ reached P (names P B) x.val := by
  have m := (reached_iff P B x x).mpr (.single (.inl rfl))
  apply maxList_mem
  intro e
  rw [e] at m
  exact List.not_mem_nil m

theorem tag_lt (x : Fin P.code.N) : tag P B x < P.code.N :=
  List.mem_range.mp (List.mem_filter.mp (tag_mem P B x)).1

theorem tag_link {x y : Fin P.code.N} (e : link P B x y) :
    tag P B x = tag P B y := by
  have le (a b : Fin P.code.N) (h : link P B a b) :
      tag P B a ≤ tag P B b := by
    let z : Fin P.code.N := ⟨_,tag_lt P B a⟩
    have walk := (reached_iff P B a z).mp (tag_mem P B a)
    have rev : link P B b a :=
      Or.elim h (fun eq => .inl eq.symm) (fun w => .inr ⟨⟨w.1.2,w.1.1⟩,Or.symm w.2⟩)
    exact le_maxList_of_mem ((reached_iff P B b z).mpr (TransGen.trans (.single rev) walk))
  exact le_antisymm (le x y e)
    (le y x (Or.elim e (fun eq => .inl eq.symm) (fun w => .inr ⟨⟨w.1.2,w.1.1⟩,Or.symm w.2⟩)))

/-- Propagate a predicate to the common greatest reachable vertex.
The hypothesis is needed only on the component of interest. -/
theorem constant_on {i : ℕ} (p : Fin P.code.N → Prop)
    (closed : ∀ x, tag P B x = i → ∀ y, link P B x y → (p x ↔ p y))
    {x y : Fin P.code.N} (hx : tag P B x = i) (hy : tag P B y = i) :
    p x ↔ p y := by
  have along (a b : Fin P.code.N) (h : TransGen (link P B) a b) (ha : tag P B a = i) :
      tag P B b = i ∧ (p a ↔ p b) := by
    revert ha
    induction h with
    | single e => exact fun ha => ⟨(tag_link P B e).symm.trans ha,closed _ ha _ e⟩
    | tail _ e ih =>
      intro ha
      obtain ⟨eq,hp⟩ := ih ha
      exact ⟨(tag_link P B e).symm.trans eq,hp.trans (closed _ eq _ e)⟩
  let z : Fin P.code.N := ⟨i,hx ▸ tag_lt P B x⟩
  have same (a : Fin P.code.N) (ha : tag P B a = i) : p a ↔ p z := by
    refine (along a z ((reached_iff P B a z).mp ?_) ha).2
    change i ∈ reached P (names P B) a.val
    rw [← ha]
    exact tag_mem P B a
  exact (same x hx).trans (same y hy).symm

def part (i : ℕ) := univ.filter fun x => x ∉ B ∧ tag P B x = i

theorem mem_part (i : ℕ) (x : Fin P.code.N) :
    x ∈ part P B i ↔ x ∉ B ∧ tag P B x = i := by simp [part]

theorem connected (i : ℕ) : ConnectedSet (HasseAdj P.code.rel) (part P B i) := by
  rintro p ⟨a,ha,hp⟩ closed x hx
  refine (constant_on P B p ?_ ((mem_part _ _ _ _).mp ha).2
    ((mem_part _ _ _ _).mp hx).2).mp hp
  intro u hu v e
  rcases e with eq | ⟨⟨nu,nv⟩,edge⟩
  · rw [eq]
  have mu := (mem_part P B i u).mpr ⟨nu,hu⟩
  have mv := (mem_part P B i v).mpr
    ⟨nv,(tag_link P B (x := u) (y := v) (.inr ⟨⟨nu,nv⟩,edge⟩)).symm.trans hu⟩
  exact ⟨fun h => closed u mu v mv h (.inl edge),fun h => closed v mv u mu h (.inr edge)⟩

end HasseJump.Frontier.Exact.Slices
