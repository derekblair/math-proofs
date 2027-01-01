import MathProofs.HasseJump.ExpressionCorePruneTwin

/-! # Reconstructing a three-colour tape

The first matching twin in the current list takes precedence over a
degree test. When no twin is available, use the forest insertion.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Term Finset
open Profiles (target)
open Woods (Quiet seed graft graft_spec near near_iff near_one)
open Slots.Syntax (named)

def put (d : Bool) (p : Poset) (v : ℕ) (s : Woods.State) : Woods.State :=
  let ts := mates d p (v :: s.1) v
  bif decide (0 < ts.length) then
    (v :: s.1,s.2.flatMap (duplicate (ts.getD 0 0) v))
  else Woods.put p v s

def build (d : Bool) (p : Poset) (xs : List ℕ) := xs.foldr (put d p) seed

structure Built (d : Bool) (p : Poset) (xs : List (Fin p.code.N)) (t : Woods.Tree (Fin p.code.N)) :
    Prop where
  code : build d p (xs.map Fin.val) = (xs.map Fin.val,named t)
  valid : t.Valid
  quiet : Quiet t
  mem : ∀ x, x ∈ t.verts ↔ x ∈ xs
  arcs : ∀ x ∈ xs, ∀ y ∈ xs, t.edge d x y ↔ target d p x y
  size : t.nodes ≤ 5*xs.length + 1

variable {d : Bool} {p : Poset} {xs : List (Fin p.code.N)} {u v : Fin p.code.N}
  {t : Woods.Tree (Fin p.code.N)}

private theorem mates_iff (i : ℕ) :
    i ∈ mates d p (v.val :: xs.map Fin.val) v.val ↔
      ∃ y ∈ (v :: xs).toFinset, y.val = i ∧ v ≠ y ∧ Same d p (v :: xs).toFinset v y := by
  apply mem_mates
  intro j
  rw [← List.map_cons,List.mem_map]
  simp only [List.mem_toFinset]

theorem Built.twin (h : Built d p xs t) (fresh : v ∉ xs) (parent : u ∈ xs)
    (tw : Same d p (v :: xs).toFinset v u) (rest : List ℕ)
    (first : mates d p (v.val :: xs.map Fin.val) v.val = u.val :: rest) :
    Built d p (v :: xs) (double u v t) := by
  have pull := double_pull d p u v h.valid (mt (h.mem v).mp fresh)
  have all (x) : replace p u v x ∈ xs ↔ x ∈ v :: xs := by
    by_cases e : x = v
    · simp [e,replace,parent]
    · simp [e,replace]
  have mem (x) := (pull.mem x).trans ((h.mem _).trans (all x))
  refine ⟨?_,pull.valid,double_quiet u v h.quiet,mem,?_,?_⟩
  · rw [List.map_cons,build,List.foldr_cons,← build,h.code]
    simp [put,first,duplicate_eq]
  · intro x hx y hy
    have hu := List.mem_toFinset.mpr (List.mem_cons_of_mem v parent)
    exact (pull.edge x ((mem x).mpr hx) y ((mem y).mpr hy)).trans
      ((h.arcs _ ((all x).mpr hx) _ ((all y).mpr hy)).trans
        (replace_eq d p hu tw x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy)))
  · rw [double_size _ _ h.valid,ite_eq_left ((h.mem u).mpr parent),List.length_cons]
    have := h.size
    omega

private theorem adjacent (a : target d p u v) : HasseAdj p.code.rel u v := by
  cases d
  · exact a
  · exact .inl a

theorem Built.isolate (h : Built d p xs t) (fresh : v ∉ xs)
    (no : mates d p (v.val :: xs.map Fin.val) v.val = [])
    (none : ∀ x ∈ xs, ¬ HasseAdj p.code.rel v x) :
    Built d p (v :: xs) (fork t (.leaf v 1)) := by
  have empty : near p v.val (xs.map Fin.val) = [] := by
    cases eq : near p v.val (xs.map Fin.val) with
    | nil => rfl
    | cons i is =>
      have m : i ∈ near p v.val (xs.map Fin.val) := by rw [eq]; exact List.mem_cons_self
      obtain ⟨x,hx,_,e⟩ := (near_iff (p := p) (v := v) (xs := xs) i).mp m
      exact (none x hx e).elim
  refine ⟨?_,⟨h.valid,trivial,?_⟩,⟨h.quiet,rfl⟩,?_,?_,?_⟩
  · rw [List.map_cons,build,List.foldr_cons,← build,h.code]
    simp [put,no,Woods.put,empty,named,Slots.Syntax.encode,List.append_assoc]
  · intro x hx m
    exact fresh ((mem_singleton.mp m) ▸ (h.mem x).mp hx)
  · intro x
    rw [verts,mem_union,verts,mem_singleton,h.mem,List.mem_cons,or_comm]
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | a <;> rcases List.mem_cons.mp hy with rfl | c
    · simp [edge,verts,h.mem,fresh,Cuts.no_loop]
    · have ne : ¬ target d p x y := fun e => none y c (adjacent e)
      simp [edge,verts,h.mem,fresh,ne]
    · have ne : ¬ target d p x y := fun e => none x a (Or.symm (adjacent e))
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
    simp only [rev,ne_eq,coversB_eq_true,true_and,and_self,iff_self]
  · exact ⟨iff_of_false (fun a => e (unique x hx (.inr a))) (fun h => e h.1),
      iff_of_false (fun a => e (unique x hx (.inl a))) (fun h => e h.1)⟩

theorem Built.attach (h : Built d p xs t) (fresh : v ∉ xs)
    (no : mates d p (v.val :: xs.map Fin.val) v.val = [])
    (parent : u ∈ xs) (adj : HasseAdj p.code.rel v u)
    (unique : ∀ y ∈ xs, HasseAdj p.code.rel v y → y = u) :
    Built d p (v :: xs) (graft u v (entry (coverRows p.code) u.val v.val) t) := by
  let b := entry (coverRows p.code) u.val v.val
  have a := graft_spec h.valid h.quiet ((h.mem u).mpr parent) (mt (h.mem v).mp fresh) b
  let s := graft u v b t
  have contact (x) (hx : x ∈ xs) :
      (s.edge true x v ↔ Covers p.code.rel x v) ∧
      (s.edge true v x ↔ Covers p.code.rel v x) := by
    obtain ⟨out,inc⟩ := a.incident x ((h.mem x).mpr hx)
    exact ⟨out.trans (sides adj unique x hx).1.symm,inc.trans (sides adj unique x hx).2.symm⟩
  refine ⟨?_,a.valid,a.quiet,?_,?_,?_⟩
  · obtain ⟨pos,eq⟩ := near_one parent adj unique
    rw [List.map_cons,build,List.foldr_cons,← build,h.code]
    simp only [put,no,List.length_nil,lt_self_iff_false,decide_false,Bool.cond_false,
      Woods.put,eq,decide_eq_false (Nat.ne_of_gt pos),Woods.expand_eq]
  · intro x
    rw [a.mem,h.mem,List.mem_cons]
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | m <;> rcases List.mem_cons.mp hy with rfl | n
    · apply iff_of_false _ (Cuts.no_loop d p _)
      cases d
      · exact fun e => ((symmetric_read s _ _).mp e).elim a.loop a.loop
      · exact a.loop
    · obtain ⟨out,inc⟩ := contact y n
      cases d
      · exact (symmetric_read s _ _).trans (or_congr inc out)
      · exact inc
    · obtain ⟨out,inc⟩ := contact x m
      cases d
      · exact (symmetric_read s _ _).trans (or_congr out inc)
      · exact out
    · have old (z) (hz : z ∈ xs) (w) (hw : w ∈ xs) :=
        a.old z ((h.mem z).mpr hz) w ((h.mem w).mpr hw)
      refine Iff.trans ?_ (h.arcs x m y n)
      cases d
      · exact (symmetric_read s x y).trans ((or_congr (old x m y n) (old y n x m)).trans
          (symmetric_read t x y).symm)
      · exact old x m y n
  · rw [a.size,List.length_cons]
    have := h.size
    omega

theorem rebuild (nd : xs.Nodup) (thin : Thin d p xs) :
    ∃ t, Built d p xs t := by
  induction xs with
  | nil =>
    exact ⟨.empty 0,rfl,trivial,trivial,by simp [verts],by simp,by simp [nodes]⟩
  | cons v xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [Thin] at thin
    obtain ⟨t,h⟩ := ih tail thin.2
    cases eq : mates d p (v.val :: xs.map Fin.val) v.val with
    | cons i rest =>
      have m : i ∈ mates d p (v.val :: xs.map Fin.val) v.val := by rw [eq]; exact List.mem_cons_self
      obtain ⟨u,hu,rfl,ne,tw⟩ := (mates_iff i).mp m
      have parent := (List.mem_cons.mp (List.mem_toFinset.mp hu)).resolve_left (Ne.symm ne)
      exact ⟨_,h.twin fresh parent tw rest eq⟩
    | nil =>
      have leaf := thin.1.resolve_right (by
        rintro ⟨u,hu,ne,tw⟩
        have found := (mates_iff (d := d) (p := p) (v := v) (xs := xs) u.val).mpr
          ⟨u,hu,rfl,ne,tw⟩
        rw [eq] at found
        contradiction)
      have later (x) (hx : x ∈ xs) := List.mem_toFinset.mpr (List.mem_cons_of_mem v hx)
      by_cases some : ∃ u ∈ xs, HasseAdj p.code.rel v u
      · obtain ⟨u,hu,e⟩ := some
        exact ⟨_,h.attach fresh eq hu e (fun y hy a => leaf y (later y hy) u (later u hu) a e)⟩
      · exact ⟨_,h.isolate fresh eq (fun y hy e => some ⟨y,hy,e⟩)⟩

end HasseJump.Clique.Search.Cores.Prune
