import MathProofs.HasseJump.ExpressionPendantPiece

/-! # A three-colour construction for every suffix -/

namespace HasseJump.Clique.Search.Pendant
open Term Finset Exterior HasseTreedepth Param
open Profiles (target)

variable {n N k : ℕ} {w : Fin n → Fin N} {p : Poset}

def suffixSet (w : Fin n → Fin N) (j : ℕ) :=
  (univ.filter fun i : Fin n => j ≤ i.val).image w

theorem suffix_mem (w : Fin n → Fin N) (j : ℕ) (x : Fin N) :
    x ∈ suffixSet w j ↔ ∃ i : Fin n, j ≤ i.val ∧ w i = x := by simp [suffixSet]

theorem suffix_guided (inj : Function.Injective w) (j : ℕ) :
    ListedTail (extras w) (suffixSet w j) := by
  refine .inr ⟨n-j,fun x m => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (extras_iff _ _).mp m
  rw [suffix_mem,extras_take_iff]
  constructor
  · rintro ⟨l,h,e⟩
    obtain rfl := inj e
    exact ⟨_,hi,h,rfl⟩
  · rintro ⟨l,_,h,e⟩
    exact ⟨l,h,e⟩

theorem tail_adj (d : Bool) (p : Poset) (x y) :
    touches (target d p) x y ↔ target false p x y := by
  cases d
  · change ((Covers p.code.rel x y ∨ Covers p.code.rel y x) ∨
      (Covers p.code.rel y x ∨ Covers p.code.rel x y)) ↔
      Covers p.code.rel x y ∨ Covers p.code.rel y x
    exact ⟨fun h => h.elim id Or.symm,Or.inl⟩
  · rfl

theorem asymmetric (d : Bool) (p : Poset) (h : d = true) (x y)
    (a : target d p x y) (b : target d p y x) : False := by
  subst d
  have : IsStrictOrder _ p.code.rel := p.isPoset
  exact asymm_of p.code.rel a.1 b.1

variable {v : Fin n → Fin p.code.N} {a b : Fin k}

theorem suffix_directed {a : Fin k} (room : 3 ≤ k) (inj : Function.Injective v)
    (path : ∀ i j, target false p (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (i : Fin n) (ab : a ≠ b) :
    ∃ u, Piece true (target true p) (ListedTail (extras v)) (suffixSet v i.val) (v i) a b u := by
  have one : ListedTail (extras v) {v i} := .inl (by simp)
  by_cases last : i.val + 1 < n
  · let j : Fin n := ⟨i.val+1,last⟩
    obtain ⟨c,ca,cb⟩ := third room a b
    obtain ⟨u,piece⟩ := suffix_directed (a := c) room inj path j cb
    have eq : suffixSet v i.val = insert (v i) (suffixSet v j.val) := by
      ext x
      rw [mem_insert,suffix_mem,suffix_mem]
      constructor
      · rintro ⟨l,hl,rfl⟩
        rcases hl.eq_or_lt with e|e
        · exact .inl (congrArg v (Fin.ext e.symm))
        exact .inr ⟨l,e,rfl⟩
      · rintro (rfl|⟨l,hl,rfl⟩)
        · exact ⟨i,le_rfl,rfl⟩
        exact ⟨l,(Nat.le_succ _).trans hl,rfl⟩
    have fresh : v i ∉ suffixSet v j.val := by
      intro m
      obtain ⟨l,h,e⟩ := (suffix_mem _ _ _).mp m
      obtain rfl := inj e
      exact (Nat.lt_irrefl _ h)
    rw [eq]
    refine extend piece ((suffix_mem _ _ _).mpr ⟨j,le_rfl,rfl⟩) fresh ab ca cb one
      (eq ▸ suffix_guided inj i.val) (Cuts.no_loop _ p _) ((tail_adj _ _ _ _).mpr
        ((path i j).mpr (.inl rfl))) (asymmetric _ p rfl _ _) ?_
    intro x hx h
    obtain ⟨l,hl,rfl⟩ := (suffix_mem _ _ _).mp hx
    have e := (path i l).mp ((tail_adj _ p _ _).mp h)
    exact congrArg v (Fin.ext (by dsimp [j] at hl ⊢; omega))
  have eq : suffixSet v i.val = {v i} := by
    ext x
    rw [suffix_mem,mem_singleton]
    exact ⟨fun ⟨j,h,e⟩ => e.symm.trans (congrArg v (Fin.ext (by omega))),
      fun e => ⟨i,le_rfl,e.symm⟩⟩
  rw [eq]
  refine ⟨leaf (v i) a,trivial,one,rfl,rfl,fun _ m h => (h (mem_singleton.mp m)).elim,?_⟩
  intro x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact iff_of_false id (Cuts.no_loop _ p _)
termination_by n - i.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_succ_lt last) (Nat.lt_succ_self i.val)

theorem suffix_piece (d : Bool) (room : 3 ≤ k) (inj : Function.Injective v)
    (path : ∀ i j, target false p (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (i : Fin n) (ab : a ≠ b) :
    ∃ u, Piece d (target d p) (ListedTail (extras v)) (suffixSet v i.val) (v i) a b u := by
  obtain ⟨u,h⟩ := suffix_directed (p := p) room inj path i ab
  cases d
  · refine ⟨u,h.valid,h.guide,h.support,h.root,h.rest,?_⟩
    intro x hx y hy
    exact (symmetric_read u x y).trans (or_congr (h.arcs x hx y hy) (h.arcs y hy x hx))
  exact ⟨u,h⟩

end HasseJump.Clique.Search.Pendant
