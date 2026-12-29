import MathProofs.HasseJump.ExpressionProbeQuery
import MathProofs.HasseJump.ExpressionCutMasks

/-! # A numerical implementation of the balanced terminal batch

Append a vertex to a copy of the current list of masks. In the
numerical calls project each mask against the canonical terminal
list. This mirrors the intersection in the finite query exactly.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset
open Cuts.Numeric (Masks code takeIn takeOut code_length inside)

abbrev Raw := List ℕ × List ℕ × List ℕ
abbrev Service := Poset × List ℕ × List ℕ → Raw

def encode {n : ℕ} (a : Answer (Fin n)) : Raw := (code a.side, code a.near, code a.far)

def Implements (f : Service) (ask : ∀ p : Poset, Oracle (Fin p.code.N)) :=
  ∀ (p : Poset) (T W : Finset (Fin p.code.N)), W ⊆ T → f (p,code T,code W) = encode (ask p T W)

def extend (L : Masks) (x : ℕ) := L ++ L.map (fun w => w ++ [x])

def masks (t : List ℕ) : Masks := t.foldl extend [[]]

def accepts (t : List ℕ) (a : Raw) :=
  decide (3 * (takeIn t a.1).length ≤ 2*t.length) &&
  decide (3 * (takeOut t a.1).length ≤ 2*t.length)

def price (a : Raw) := max a.2.1.length a.2.2.length

def prefer (a b : Raw) := bif decide (price a ≤ price b) then a else b

/-- Repeating the first comparison leaves the seed unchanged. -/
def winner (xs : List Raw) := xs.foldl prefer (xs.getD 0 ([],[],[]))

def chooseCut (f : Service) (q : Poset × List ℕ) : Raw :=
  winner (((masks q.2).map (fun w => f (q.1,q.2,takeIn q.2 w))).filter (accepts q.2))

variable {n : ℕ}

private def readMask (n : ℕ) (w : List ℕ) := (univ : Finset (Fin n)).filter fun i => i.val ∈ w

private theorem read_snoc (w : List ℕ) (x : Fin n) :
    readMask n (w ++ [x.val]) = insert x (readMask n w) := by
  ext i
  simp only [readMask,mem_filter,mem_univ,true_and,List.mem_append,List.mem_singleton,
    Fin.val_inj,mem_insert,or_comm]

private theorem masks_eq (l : List (Fin n)) :
    (masks (l.map Fin.val)).map (readMask n) = subsets l.reverse := by
  induction l using List.reverseRecOn with
  | nil => simp [masks,readMask,subsets]
  | append_singleton l x ih =>
    have step : masks ((l ++ [x]).map Fin.val) = extend (masks (l.map Fin.val)) x.val := by
      rw [masks,List.map_append,List.foldl_append] <;> rfl
    rw [step]
    simp only [extend,List.map_append,List.map_map,List.reverse_append,List.reverse_singleton,
      List.singleton_append,subsets,← ih,Function.comp_def,read_snoc]

private theorem project (T : Finset (Fin n)) (w : List ℕ) :
    takeIn (code T) w = code (T ∩ readMask n w) ∧
    takeOut (code T) w = code (T ∩ (univ \ readMask n w)) := by
  obtain ⟨S,_,left,right⟩ := Cuts.Numeric.parts T w
  have eq : S = T ∩ readMask n w := by
    ext i
    rw [← inside S i,← left,takeIn,List.mem_filter,inside,decide_eq_true_eq]
    simp [readMask]
  rw [left,right,eq]
  refine ⟨rfl,congrArg code ?_⟩
  ext i
  simp only [mem_sdiff,mem_inter,mem_univ]
  tauto

theorem project_code (T A : Finset (Fin n)) :
    takeIn (code T) (code A) = code (T ∩ A) ∧
    takeOut (code T) (code A) = code (T ∩ (univ \ A)) := by
  have e : readMask n (code A) = A := by
    ext i
    simp [readMask,inside]
  simpa only [e] using project T (code A)

private theorem accepts_eq (T : Finset (Fin n)) (a : Answer (Fin n)) :
    accepts (code T) (encode a) =
    decide (3 * (T ∩ a.side).card ≤ 2 * T.card ∧
      3 * (T ∩ (univ \ a.side)).card ≤ 2 * T.card) := by
  obtain ⟨l,r⟩ := project_code T a.side
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,encode,l,r,code_length,Bool.and_eq_true,decide_eq_true_eq]

private theorem prefer_eq (a b : Answer (Fin n)) :
    prefer (encode a) (encode b) = encode (cheaper a b) := by
  have e (c : Answer (Fin n)) : price (encode c) = c.price := by
    simp only [price,encode,code_length,Answer.price]
  rw [prefer,e,e,cheaper]
  by_cases le : a.price ≤ b.price
  · rw [decide_eq_true le,Bool.cond_true,if_pos le]
  · rw [decide_eq_false le,Bool.cond_false,if_neg le]

private theorem fold_eq (a : Answer (Fin n)) (xs : List (Answer (Fin n))) :
    (xs.map encode).foldl prefer (encode a) = encode (xs.foldl cheaper a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,prefer_eq,ih]

variable {f : Service} {ask : ∀ p : Poset, Oracle (Fin p.code.N)}

theorem chooseCut_eq (h : Implements f ask) (p : Poset) (T : Finset (Fin p.code.N)) :
    chooseCut f (p,code T) = encode (query (ask p) T) := by
  have rows : (masks (code T)).map (fun w => f (p,code T,takeIn (code T) w)) =
      ((subsets (Frontier.Exact.row T).reverse).map (fun W => ask p T (T ∩ W))).map encode := by
    rw [← masks_eq,List.map_map,List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_def,(project T w).1]
    exact h _ _ _ inter_subset_left
  have answers : ((masks (code T)).map (fun w => f (p,code T,takeIn (code T) w))).filter
      (accepts (code T)) = (batch (ask p) T).map encode := by
    rw [rows,List.filter_map,batch]
    exact congrArg (List.map encode) (List.filter_congr fun a _ => accepts_eq T a)
  simp only [chooseCut,answers]
  rw [query]
  cases batch (ask p) T with
  | nil =>
    have e : code (∅ : Finset (Fin p.code.N)) = [] := by
      simp [code,Frontier.Exact.row,Frontier.listing]
    simp [winner,encode,e]
  | cons a xs =>
    rw [winner,List.map_cons,List.getD_cons_zero,List.foldl_cons,prefer_eq]
    have e : cheaper a a = a := by simp [cheaper]
    rw [e,fold_eq]

end HasseJump.Clique.Search.Probe.Numeric
