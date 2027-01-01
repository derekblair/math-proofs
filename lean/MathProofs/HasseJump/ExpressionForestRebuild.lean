import MathProofs.HasseJump.ExpressionForestTape
import MathProofs.HasseJump.ExpressionForestPeelProof

/-! # Exact directed covers after each insertion -/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param Term Finset
open Slots.Syntax (named)

structure Built (p : Poset) (xs : List (Fin p.code.N)) (t : Tree (Fin p.code.N)) : Prop where
  code : build p (xs.map Fin.val) = (xs.map Fin.val,named t)
  valid : t.Valid
  quiet : Quiet t
  mem : ∀ x, x ∈ t.verts ↔ x ∈ xs
  arcs : ∀ x ∈ xs, ∀ y ∈ xs, t.edge true x y ↔ Covers p.code.rel x y
  size : t.nodes ≤ 5*xs.length + 1

variable {p : Poset} {xs : List (Fin p.code.N)} {u v : Fin p.code.N}
  {t : Tree (Fin p.code.N)}

private theorem no_loop (x : Fin p.code.N) : ¬ Covers p.code.rel x x :=
  fun h => h.2 x h.1 h.1

theorem Built.isolate (h : Built p xs t) (fresh : v ∉ xs)
    (none : ∀ x ∈ xs, ¬ HasseAdj p.code.rel v x) :
    Built p (v :: xs) (fork t (.leaf v 1)) := by
  have empty : near p v.val (xs.map Fin.val) = [] := by
    cases eq : near p v.val (xs.map Fin.val) with
    | nil => rfl
    | cons i is =>
      have m : i ∈ near p v.val (xs.map Fin.val) := by rw [eq]; exact List.mem_cons_self
      obtain ⟨x,hx,_,e⟩ := (near_iff (p := p) (v := v) (xs := xs) i).mp m
      exact (none x hx e).elim
  refine ⟨?_,⟨h.valid,trivial,?_⟩,⟨h.quiet,rfl⟩,?_,?_,?_⟩
  · rw [List.map_cons,build,List.foldr_cons,← build,h.code]
    simp [put,empty,named,Slots.Syntax.encode,List.append_assoc]
  · intro x hx m
    exact fresh ((mem_singleton.mp m) ▸ (h.mem x).mp hx)
  · intro x
    rw [verts,mem_union,verts,mem_singleton,h.mem,List.mem_cons,or_comm]
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | a <;> rcases List.mem_cons.mp hy with rfl | c
    · simp [edge,verts,h.mem,fresh,no_loop (p := p)]
    · have ne : ¬ Covers p.code.rel x y := fun e => none y c (.inl e)
      simp [edge,verts,h.mem,fresh,ne]
    · have ne : ¬ Covers p.code.rel x y := fun e => none x a (.inr e)
      simp [edge,verts,h.mem,fresh,ne]
    · simp [edge,verts,h.mem,a,c,h.arcs x a y c]
  · rw [nodes,nodes,List.length_cons]
    have := h.size
    omega

private theorem sides (adj : HasseAdj p.code.rel v u)
    (unique : ∀ y ∈ xs, HasseAdj p.code.rel v y → y = u)
    (x) (hx : x ∈ xs) :
    let b := entry (coverRows p.code) u.val v.val
    (Covers p.code.rel x v ↔ x = u ∧ b = true) ∧
    (Covers p.code.rel v x ↔ x = u ∧ b = false) := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have rev : Covers p.code.rel v u ↔ ¬ Covers p.code.rel u v :=
    ⟨fun a c => asymm_of p.code.rel a.1 c.1,fun no => Or.resolve_right adj no⟩
  simp only [entry_coverRows,coversB_eq_true,Bool.eq_false_iff]
  by_cases e : x = u
  · subst x
    simp only [rev,ne_eq,coversB_eq_true,true_and,eq_self_iff_true,and_self,iff_self]
  · exact ⟨iff_of_false (fun a => e (unique x hx (.inr a))) (fun h => e h.1),
      iff_of_false (fun a => e (unique x hx (.inl a))) (fun h => e h.1)⟩

theorem Built.attach (h : Built p xs t) (fresh : v ∉ xs)
    (parent : u ∈ xs) (adj : HasseAdj p.code.rel v u)
    (unique : ∀ y ∈ xs, HasseAdj p.code.rel v y → y = u) :
    Built p (v :: xs) (graft u v (entry (coverRows p.code) u.val v.val) t) := by
  let b := entry (coverRows p.code) u.val v.val
  have a := graft_spec h.valid h.quiet ((h.mem u).mpr parent) (mt (h.mem v).mp fresh) b
  refine ⟨?_,a.valid,a.quiet,?_,?_,?_⟩
  · obtain ⟨pos,eq⟩ := near_one parent adj unique
    rw [List.map_cons,build,List.foldr_cons,← build,h.code]
    simp only [put,eq,decide_eq_false (Nat.ne_of_gt pos),Bool.cond_false,expand_eq]
  · intro x
    rw [a.mem,h.mem,List.mem_cons]
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | m <;> rcases List.mem_cons.mp hy with rfl | n
    · exact iff_of_false a.loop (no_loop (p := p) _)
    · exact (a.incident y ((h.mem y).mpr n)).2.trans (sides adj unique y n).2.symm
    · exact (a.incident x ((h.mem x).mpr m)).1.trans (sides adj unique x m).1.symm
    · exact (a.old x ((h.mem x).mpr m) y ((h.mem y).mpr n)).trans (h.arcs x m y n)
  · rw [a.size,List.length_cons]
    have := h.size
    omega

theorem rebuild (nd : xs.Nodup) (thin : Sparse (HasseAdj p.code.rel) xs) :
    ∃ t, Built p xs t := by
  induction xs with
  | nil =>
    exact ⟨.empty 0,rfl,trivial,trivial,by simp [verts],by simp,by simp [nodes]⟩
  | cons v xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [Sparse] at thin
    obtain ⟨t,h⟩ := ih tail thin.2
    by_cases some : ∃ u ∈ xs, HasseAdj p.code.rel v u
    · obtain ⟨u,hu,e⟩ := some
      exact ⟨_,h.attach fresh hu e (fun y hy a => thin.1 y hy u hu a e)⟩
    · exact ⟨_,h.isolate fresh (fun y hy e => some ⟨y,hy,e⟩)⟩

end HasseJump.Clique.Search.Woods
