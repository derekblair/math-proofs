import MathProofs.HasseJump.Refinement

/-! # Recovering a vertex list without enumerating permutations -/
namespace HasseJump.Refinement
open Relation Finset HasseTreedepth
variable {V : Type} [DecidableEq V]

def link (cov S : V → V → Bool) (x y : V) :=
  decide (x = y) || cov x y || S y x

def realize (all : List V) (ord cov S : V → V → Bool) :=
  let first := all.foldl (splitAtTest fun a x => ord x a) all
  all.foldl (splitAtTest fun a x => (flood (link cov S) all a).any fun b =>
    decide (x = b)) first

variable [Fintype V] {lt : V → V → Prop} [IsStrictOrder V lt] [DecidableRel lt]
  {S : V → V → Bool}

theorem realize_correct (all : List V) (nd : all.Nodup) (tot : ∀ x, x ∈ all)
    (hf : Feasible (coversB lt) S) :
    let w := realize all (fun x y => decide (lt x y)) (coversB lt) S
    w ∈ exts lt univ ∧ ∀ x y, S x y = true → selOf lt (posUnder w) x y = true := by
  let t := link (coversB lt) S
  let d := fun a x => decide (lt x a)
  let p := fun a x => (flood t all a).any fun b => decide (x = b)
  let w := realize all (fun x y => decide (lt x y)) (coversB lt) S
  have pe (a x) : p a x = true ↔ ReflTransGen (fun i j => t i j = true) x a := by
    rw [← flood_iff t all tot (by simp [t,link])]
    simp [p]
  have pm : w.Perm all := (perm p all _).trans (perm d all all)
  have total (x) : x ∈ w := pm.mem_iff.mpr (tot x)
  have full (x) : x ∈ all.reverse := List.mem_reverse.mpr (tot x)
  have first : (all.foldl (splitAtTest d) all).Pairwise (fun x y => ¬ lt y x) := by
    apply (sorted d all all (R := fun _ _ => True) (by exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)).imp
    intro x y h e
    have eq := (monotone h (fun a ha => decide_eq_true (trans_of lt e
      (of_decide_eq_true ha)))).2 x (full x)
    simp [d,e,irrefl] at eq
  have hw : w.Pairwise (Before p (fun x y => ¬ lt y x) all.reverse) := sorted p all _ first
  have down {x y} (e : t x y = true) (a) (h : p a y = true) : p a x = true :=
    (pe _ _).mpr (.head e ((pe _ _).mp h))
  have ext : w ∈ exts lt univ := by
    refine mem_exts.mpr ⟨pm.nodup_iff.mpr nd, by simp [total],
      (pairwise_covers_iff (pm.nodup_iff.mpr nd) total).mp (hw.imp ?_)⟩
    intro x y h e
    exact (monotone h (down (by simp [t, link, (coversB_eq_true lt).mpr e]))).1 e.1
  refine ⟨ext, ?_⟩
  obtain ⟨sub,ho,hi,f,lab⟩ := hf
  have path {x y} (h : ReflTransGen (fun i j => t i j = true) x y) :
      f x ≤ f y ∧ (f x = f y → blockOf S x = blockOf S y) := by
    induction h with
    | refl => exact ⟨le_rfl, fun _ => rfl⟩
    | @tail b c _ e ih =>
      have step : f b < f c ∨ (f b = f c ∧ blockOf S b = blockOf S c) := by
        simp only [t, link, Bool.or_eq_true, decide_eq_true_eq] at e
        rcases e with (rfl | e) | e
        · exact .inr ⟨rfl,rfl⟩
        · cases h : S b c with
          | false => exact .inl ((lab _ _ e).2 h)
          | true => exact .inr ⟨(lab _ _ e).1 h, Quot.sound h⟩
        · exact .inr ⟨((lab _ _ (sub _ _ e)).1 e).symm, Eq.symm (Quot.sound e)⟩
      rcases step with l | ⟨eq,hb⟩
      · exact ⟨ih.1.trans l.le, fun h => False.elim ((lt_of_le_of_lt ih.1 l).ne h)⟩
      · exact ⟨ih.1.trans_eq eq, fun h => (ih.2 (h.trans eq.symm)).trans hb⟩
  have cmp {a b} (h : ReflTransGen (fun i j => S i j = true) a b) : a = b ∨ lt a b := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      have l := ((coversB_eq_true lt).mp (sub _ _ e)).1
      rcases ih with rfl | g
      · exact .inr l
      · exact .inr (trans_of lt g l)
  have pos := pos_of_mem_exts ext
  have ordered {x y} (h : posUnder w x < posUnder w y) :
      Before p (fun x y => ¬ lt y x) all.reverse x y := by
    have g := List.pairwise_iff_getElem.mp hw _ _ (idxOf_lt_length (total x))
      (idxOf_lt_length (total y)) h
    rwa [List.getElem_idxOf, List.getElem_idxOf] at g
  intro x y e
  have cov := (coversB_eq_true lt).mp (sub x y e)
  refine (selOf_eq_true lt).mpr ⟨?_,cov.1⟩
  have xy := pos.2 x y cov.1
  by_contra ne
  change posUnder w x + 1 ≠ posUnder w y at ne
  obtain ⟨z,hz⟩ := pos.1.2.1 (posUnder w x + 1) (by have := pos.1.2.2 y; omega)
  have xz : posUnder w x < posUnder w z := by omega
  have zy : posUnder w z < posUnder w y := by omega
  have eq (a) : p a x = p a y := Bool.eq_iff_iff.mpr
    ⟨down (by simp [t,link,e]) a, down (by simp [t,link,sub _ _ e]) a⟩
  have same := convex (ordered xz) (ordered zy) eq
  have both (a b) (he : p b a = p b b) := (pe b a).mp
    (he.trans ((pe b b).mpr .refl))
  have h1 := path (both x z (same z (full z)))
  have h2 := path (both z x (same x (full x)).symm)
  have bx := h1.2 (le_antisymm h1.1 h2.1)
  have strict {a b} (hb : blockOf S a = blockOf S b) (l : posUnder w a < posUnder w b) :
      lt a b := by
    rcases block_comparable ho hi hb with h | h
    · rcases cmp h with rfl | g
      · omega
      · exact g
    · rcases cmp h with rfl | g
      · omega
      · exact False.elim ((pos.2 _ _ g).asymm l)
  exact cov.2 z (strict bx xz) (strict (bx.symm.trans (Quot.sound e)) zy)
end HasseJump.Refinement
