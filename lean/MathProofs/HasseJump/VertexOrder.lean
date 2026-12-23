import MathProofs.HasseJump.RealizationCost
import MathProofs.HasseJump.BinaryCorrect

/-! # Binary optimization with vertex-list output -/
namespace HasseJump.Binary
open HasseTreedepth Param Finset Refinement

private theorem product_cell {V : Type} (l r : List V) (f : V × V → Bool)
    (i j : ℕ) (hi : i < l.length) (hj : j < r.length) :
    ((l ×ˢ r).map f).getD (i * r.length + j) false = f (l[i],r[j]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.product_cons, List.map_append]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, getD_of_lt _ (by simp; omega),
        List.getElem_append_left (by simpa), List.getElem_map, List.getElem_map]
      rfl
    | succ i =>
      have h : i < l.length := by simpa using hi
      have k : i * r.length + j < l.length * r.length := by
        have := Nat.mul_le_mul_right r.length (show i+1 ≤ l.length from h)
        rw [Nat.succ_mul] at this
        omega
      rw [Nat.succ_mul, getD_of_lt _ (by simp [List.length_product]; omega),
        List.getElem_append_right (by simp; omega)]
      have e := ih i h
      rw [getD_of_lt _ (by simpa [List.length_product])] at e
      simp only [List.length_map, List.getElem_cons_succ]
      convert e using 1; congr 1; omega

theorem map_realize {V : Type} [DecidableEq V] (g : V → ℕ) (inj : Function.Injective g)
    (l : List V) (o c s : ℕ → ℕ → Bool) :
    realize (l.map g) o c s = (realize l (fun x y => o (g x) (g y))
      (fun x y => c (g x) (g y)) (fun x y => s (g x) (g y))).map g := by
  have split (p : ℕ → ℕ → Bool) (w : List V) :
      (l.map g).foldl (splitAtTest p) (w.map g) =
        (l.foldl (splitAtTest fun a x => p (g a) (g x)) w).map g := by
    rw [List.foldl_map]
    apply List.foldl_hom (List.map g)
    intro b a
    simp only [splitAtTest,List.filter_map,List.map_append,Function.comp_def]
  have fl (a : V) : flood (link c s) (l.map g) (g a) =
      (flood (link (fun x y => c (g x) (g y)) (fun x y => s (g x) (g y))) l a).map g := by
    unfold flood
    rw [List.foldl_map, show [g a] = [a].map g from rfl]
    apply List.foldl_hom (List.map g)
    intro b _
    simp only [grow,List.filter_map,List.any_map,Function.comp_def,link,inj.eq_iff]
  unfold realize
  dsimp only
  rw [split, split]
  simp only [fl,List.any_map,Function.comp_def,inj.eq_iff]

def vertices (x : Job) := finish x.1.val.1.code (answer x)

theorem finish_correct (p : Poset) (r : Matrix) (bits : List Bool)
    (ansOpt : ∃ u ∈ exts p.code.rel univ, bits =
      ((pairs p.code.N).map fun e => selOf p.code.rel (posUnder u) e.1 e.2) ∧
      ∀ z ∈ exts p.code.rel univ, bumpWeight p.code.rel (scores p.code.N r) z ≤
        bumpWeight p.code.rel (scores p.code.N r) u) :
    let P := p.code
    ∃ w ∈ exts P.rel univ, finish P bits = w.map Fin.val ∧
      ∀ z ∈ exts P.rel univ, bumpWeight P.rel (scores P.N r) z ≤
        bumpWeight P.rel (scores P.N r) w := by
  let P := p.code
  have : IsStrictOrder _ P.rel := p.isPoset
  obtain ⟨u,hu,ans,opt⟩ := ansOpt
  have h := pos_of_mem_exts hu
  have hf := selOf_feasible h.1.1 h.1.2.1 h.1.2.2 h.2
  obtain ⟨hw,adj⟩ := realize_correct (List.finRange P.N) (List.nodup_finRange _) (by simp) hf
  refine ⟨_,hw,?_,fun z hz => (opt z hz).trans (sum_le_sum_of_subset_of_nonneg
    (fun e he => mem_arcsOf.mpr (adj _ _ (mem_arcsOf.mp he))) (fun _ _ _ => Nat.zero_le _))⟩
  have cell (i j : Fin P.N) : bits.getD (i.val * P.N + j.val) false =
      selOf P.rel (posUnder u) i j := by
    rw [ans]
    simpa [pairs] using! product_cell (List.finRange P.N) (List.finRange P.N)
      (fun e => selOf P.rel (posUnder u) e.1 e.2) i.val j.val (by simp) (by simp)
  have hv : (List.finRange P.N).map Fin.val = List.range P.N := by
    apply List.ext_getElem <;> simp
  change finish P bits = _
  rw [finish, ← hv, map_realize Fin.val Fin.val_injective]
  have ord (i j : Fin P.N) : entry (rowsOf P.lt) i j = decide (P.rel i j) := by
    rw [entry_rowsOf P i.isLt j.isLt]
    exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  simp only [ord, entry_coverRows, cell]
  rfl

theorem vertices_correct (x : Job) :
    let P := x.1.val.1.code
    ∃ w ∈ exts P.rel univ, vertices x = w.map Fin.val ∧
      ∀ z ∈ exts P.rel univ, bumpWeight P.rel (scores P.N x.2) z ≤
        bumpWeight P.rel (scores P.N x.2) w := by
  exact finish_correct x.1.val.1 x.2 (answer x) (answer_correct x)

theorem vertices_time (M : CostModel) :
    ∃ (t : Job → ℕ) (C E : ℕ), M.Runs vertices t ∧
      ∀ x, t x ≤ C * ((Q (orderDepth x.1 + 2) + 1) * (csize x + 1)) ^ E := by
  apply post_time M (fun x r => finish x.1.val.1.code r)
  have o : PTS M fun q : StIn × Job => q.2.1.val := PTS.snd.fst'.recode fun _ => rfl
  exact ((o.fst'.comp pts_posetCode).pair pts_padded).comp pts_finish

end HasseJump.Binary
