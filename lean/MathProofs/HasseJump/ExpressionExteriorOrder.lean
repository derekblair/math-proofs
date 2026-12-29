import MathProofs.HasseJump.ExpressionExteriorIntervals

/-! # From an expression to just a permutation of its vertices

Every subterm occupies an interval of the leaf list. The converse
search need not be told the bracketing, the colours or any future bit.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax Term
open Coded (leaves origin)
open Profiles (target width)
open Cuts.Numeric (code)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

theorem leaf_set (t : Term (Fin n) (Fin k)) :
    Frontier.listing (List.range n) (leaves (named t)).toFinset = code t.verts := by
  rw [← List.map_coe_finRange_eq_range,Frontier.listing,List.filter_map,code,
    Frontier.Exact.row,Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,decide_eq_true_eq,List.mem_toFinset,origin,Fin.val_inj,
    exists_eq_right]

theorem leaf_perm {d : Bool} {G : Fin n → Fin n → Prop} (h : t.Presents d G) :
    (leaves (named t)).Perm (List.range n) := by
  have clean := (Coded.clean_iff t).mpr h.1
  rw [Coded.clean,Bool.and_eq_true,decide_eq_true_eq,Coded.unique_iff] at clean
  apply (List.perm_ext_iff_of_nodup clean.1 List.nodup_range).mpr
  intro i
  rw [origin,List.mem_range]
  exact ⟨fun ⟨x,_,e⟩ => e ▸ x.isLt,fun hi => ⟨⟨i,hi⟩,h.2.1 _,rfl⟩⟩

theorem leaf_intervals (t : Term (Fin n) (Fin k)) (l r : List ℕ) :
    Guided (Listed (intervals n (l ++ leaves (named t) ++ r))) t := by
  have root (u : Term (Fin n) (Fin k)) (x y : List ℕ) :
      Listed (intervals n (x ++ leaves (named u) ++ y)) u.verts := by
    rw [Listed,← leaf_set]
    exact infix_mem _ _ _ _
  induction t generalizing l r with
  | empty i => exact root (empty i) l r
  | leaf x i => exact root (leaf x i) l r
  | paint i j t ih =>
    have e : leaves (named (paint i j t)) = leaves (named t) := by simp [leaves,named,encode]
    rw [e]
    exact ih l r
  | link i j t ih =>
    have e : leaves (named (link i j t)) = leaves (named t) := by simp [leaves,named,encode]
    rw [e]
    exact ih l r
  | fork a b ia ib =>
    have e : leaves (named (fork a b)) = leaves (named a) ++ leaves (named b) := by
      simp [leaves,named,encode]
    refine ⟨root (fork a b) l r,?_,?_⟩
    · simpa only [e,List.append_assoc] using ia l (leaves (named b) ++ r)
    · simpa only [e,List.append_assoc] using ib (l ++ leaves (named a)) r

def ordered (p : Poset) (xs : List ℕ) : Input := (p,intervals p.code.N xs)

theorem own_order {d : Bool} {p : Poset} {u : Term (Fin p.code.N) (Fin k)}
    (h : u.Presents d (target d p)) :
    AdmitsOn d p (intervals p.code.N (leaves (named u))) k := by
  refine ⟨u,?_,h⟩
  simpa using leaf_intervals u [] []

theorem permutation_iff (d : Bool) (p : Poset) (j : ℕ) :
    width d p ≤ j ↔ ∃ xs : List ℕ, xs.Perm (List.range p.code.N) ∧
      AdmitsOn d p (intervals p.code.N xs) j := by
  constructor
  · intro le
    obtain ⟨u,h⟩ := ((Profiles.original_spec d p).2.1 j).mpr le
    exact ⟨_,leaf_perm h,own_order h⟩
  · rintro ⟨_,_,h⟩
    exact h.lower

end HasseJump.Clique.Search.Exterior
