import MathProofs.HasseJump.ExpressionExteriorPairs

/-! # Exactly m+1 colours suffice for the prescribed order

Keep the outstanding left ends distinct. After the first arc we can
reuse colour zero for each new right end. Colour m holds finished pairs.
-/

namespace HasseJump.Clique.Search.Exterior.Matching
open HasseTreedepth Param Term Finset Slots.Syntax
open Profiles (target)

private theorem left (m i : ℕ) (le : i ≤ m) :
    ∃ t : Term (Fin (m+m)) (Fin (m+1)), t.Valid ∧
      (∀ x, x ∈ t.verts ↔ x.val < i) ∧ (∀ x ∈ t.verts, (t.color x).val = x.val) ∧
      (∀ x y, ¬ t.edge true x y) ∧ Coded.leaves (named t) = List.range i := by
  induction i with
  | zero => exact ⟨.empty 0,trivial,by simp [verts],by simp [verts],by simp [edge],rfl⟩
  | succ i ih =>
    obtain ⟨t,v,s,c,a,e⟩ := ih (by omega)
    let z : Fin (m+m) := ⟨i,by omega⟩
    let b : Fin (m+1) := ⟨i,by omega⟩
    refine ⟨fork t (leaf z b),⟨v,trivial,?_⟩,?_,?_,?_,?_⟩
    · intro x hx hz
      have eq : x = z := mem_singleton.mp hz
      subst x
      exact Nat.lt_irrefl i ((s z).mp hx)
    · intro x
      simp only [verts,mem_union,s,mem_singleton,← Fin.val_inj,z]
      omega
    · intro x hx
      rw [color]
      rw [verts,mem_union,verts,mem_singleton] at hx
      split
      · exact c x (by assumption)
      · rw [hx.resolve_left (by assumption)] <;> rfl
    · simp [edge,a]
    · have eq : Coded.leaves (named (fork t (leaf z b))) =
          Coded.leaves (named t) ++ [i] := by simp [Coded.leaves,named,encode,z]
      rw [eq,e]
      exact List.range_succ.symm

private theorem prefixTerm (m i : ℕ) (le : i ≤ m) :
    ∃ t : Term (Fin (m+m)) (Fin (m+1)), t.Valid ∧
      (∀ x, x ∈ t.verts ↔ x.val < m+i) ∧
      (∀ x ∈ t.verts, (t.color x).val = if i ≤ x.val ∧ x.val < m then x.val else m) ∧
      (∀ x ∈ t.verts, ∀ y ∈ t.verts, t.edge true x y ↔ x.val+m = y.val) ∧
      Coded.leaves (named t) = List.range (m+i) := by
  induction i with
  | zero =>
    obtain ⟨t,v,s,c,a,e⟩ := left m m le_rfl
    refine ⟨t,v,s,fun x hx => ?_,fun x hx y hy => ?_,e⟩
    · rw [c x hx,if_pos ⟨Nat.zero_le _,(s x).mp hx⟩]
    · have := (s y).mp hy
      exact iff_of_false (a x y) (by omega)
  | succ i ih =>
    obtain ⟨t,v,s,c,a,e⟩ := ih (by omega)
    let z : Fin (m+m) := ⟨m+i,by omega⟩
    let b : Fin (m+1) := ⟨i,by omega⟩
    let f : Fin (m+1) := ⟨if i = 0 then m else 0,by split <;> omega⟩
    let r : Fin (m+1) := ⟨m,by omega⟩
    let u := fork t (leaf z f)
    have good : u.Valid := by
      refine ⟨v,trivial,fun x hx hz => ?_⟩
      have eq : x = z := mem_singleton.mp hz
      subst x
      exact Nat.lt_irrefl (m+i) ((s z).mp hx)
    have mem (x) : x ∈ u.verts ↔ x.val < m+i.succ := by
      simp only [u,verts,mem_union,s,mem_singleton,← Fin.val_inj,z]
      omega
    have ink (x) (hx : x ∈ u.verts) :
        (u.color x).val = if x.val = m+i then f.val else
          if i ≤ x.val ∧ x.val < m then x.val else m := by
      simp only [u,color]
      by_cases h : x ∈ t.verts
      · rw [if_pos h,c x h,if_neg ((s x).mp h).ne]
      have bound := (mem x).mp hx
      have out := mt (s x).mpr h
      rw [if_neg h,if_pos (show x.val = m+i by omega)]
    have ne : b ≠ f := by
      simp only [ne_eq,← Fin.val_inj,b,f]
      split <;> omega
    have one (x) (hx : x ∈ u.verts) : u.color x = b ↔ x.val = i := by
      rw [← Fin.val_inj,ink x hx]
      dsimp only [b,f]
      split_ifs <;> omega
    have two (x) (hx : x ∈ u.verts) : u.color x = f ↔ x.val = m+i := by
      rw [← Fin.val_inj,ink x hx]
      dsimp only [f]
      have bound := (mem x).mp hx
      split_ifs <;> omega
    refine ⟨paint f r (paint b r (link b f u)),⟨good,ne⟩,mem,?_,?_,?_⟩
    · intro x hx
      change (recode f r (recode b r (u.color x))).val = _
      by_cases h : x.val = i
      · rw [recode,recode,if_pos ((one x hx).mpr h),if_neg (show ¬(i.succ ≤ x.val ∧ x.val < m) by omega)]
        split <;> rfl
      rw [recode,recode,if_neg (mt (one x hx).mp h)]
      by_cases last : x.val = m+i
      · rw [if_pos ((two x hx).mpr last),if_neg (show ¬(i.succ ≤ x.val ∧ x.val < m) by omega)] <;> rfl
      rw [if_neg (mt (two x hx).mp last),ink x hx,if_neg last]
      split_ifs <;> omega
    · intro x hx y hy
      have old : u.edge true x y ↔ x ∈ t.verts ∧ y ∈ t.verts ∧ x.val+m = y.val := by
        simp only [u,edge,and_false,or_false]
        exact and_congr_right fun l => and_congr_right fun k => a x l y k
      change u.edge true x y ∨ rect true b f (u.color x) (u.color y) ↔ _
      simp only [old,s,rect,one x hx,two y hy,Bool.true_eq_false,false_and,or_false]
      have := (mem y).mp hy
      omega
    · have eq : Coded.leaves (named (paint f r (paint b r (link b f u)))) =
          Coded.leaves (named t) ++ [m+i] := by simp [Coded.leaves,named,encode,u,z]
      rw [eq,e]
      exact List.range_succ.symm

theorem upper (d : Bool) (m : ℕ) : AdmitsOn d (diagram m) (natural (diagram m)) (m+1) := by
  obtain ⟨t,v,s,_,a,e⟩ := prefixTerm m m le_rfl
  have full (x) := (s x).mpr x.isLt
  have h : t.Presents true (Covers (diagram m).code.rel) := by
    refine ⟨v,full,fun x y => ?_⟩
    erw [a x (full x) y (full y),arcs]
    omega
  have pres : t.Presents d (target d (diagram m)) := by
    cases d
    · exact Flat.forget h
    · exact h
  have hit := own_order (p := diagram m) pres
  erw [e] at hit
  exact hit

theorem sharp (d : Bool) {m : ℕ} (pos : 0 < m) :
    winner d (diagram m,natural (diagram m)) = m+1 := by
  let q : Input := (diagram m,natural (diagram m))
  exact Nat.le_antisymm (winner_le (q := q) (upper d m))
    (interval_lower pos (success (q := q) (upper d m)))

end HasseJump.Clique.Search.Exterior.Matching
