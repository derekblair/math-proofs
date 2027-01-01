import MathProofs.HasseJump.ExpressionProbeElim

/-! # Membership after scanning the columns

Each step kills the chosen coordinate of the entire new span. The
subspace inclusion keeps earlier coordinates zero. At the end the
query belongs exactly when its residual vector vanishes.
-/

namespace HasseJump.Clique.Search.Probe.Elim

variable {n : ℕ}

theorem step_zero (s : Sheet) (i : Fin n) :
    ∀ v ∈ hull n (step n s i.val).1, v i = 0 := by
  intro v hv
  refine Submodule.span_induction (p := fun (u : Fin n → ZMod 2) _ => u i = 0)
    ?_ rfl ?_ ?_ hv
  · rintro _ ⟨r,m,rfl⟩
    change r ∈ s.1.map (clearRow n i.val (pivot s.1 i.val)) at m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    rw [vector_clear i,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases pivot_spec s.1 i.val with ⟨_,bit⟩ | ⟨_,none⟩
    · have one : vector n (pivot s.1 i.val) i = 1 := by rw [vector,bit,if_pos rfl]
      rw [one,mul_one,sub_self]
    · have z : vector n u i = 0 := by rw [vector,none u hu,if_neg Bool.false_ne_true]
      rw [z,zero_mul,sub_zero]
  · intro u w _ _ a b
    rw [Pi.add_apply,a,b,add_zero]
  · intro c u _ h
    rw [Pi.smul_apply,h,smul_zero]

theorem scan_spec (s : Sheet) (js : List ℕ) (lt : ∀ j ∈ js, j < n) :
    (Inside n (js.foldl (step n) s) ↔ Inside n s) ∧
    ∀ i : Fin n, i.val ∈ js → ∀ v ∈ hull n (js.foldl (step n) s).1, v i = 0 := by
  induction js using List.reverseRecOn with
  | nil => exact ⟨Iff.rfl,fun _ m => (List.not_mem_nil m).elim⟩
  | append_singleton js j ih =>
    obtain ⟨same,zero⟩ := ih (fun k m => lt k (List.mem_append_left _ m))
    let x : Fin n := ⟨j,lt j (List.mem_append_right _ List.mem_cons_self)⟩
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨(step_iff (js.foldl (step n) s) x).trans same,?_⟩
    intro i m v hv
    rcases List.mem_append.mp m with earlier | last
    · exact zero i earlier v (step_le (js.foldl (step n) s) x hv)
    · have eq : i = x := Fin.ext (List.mem_singleton.mp last)
      rw [eq]
      exact step_zero (js.foldl (step n) s) x v hv

def run (n : ℕ) (s : Sheet) : Sheet := (List.range n).foldl (step n) s

theorem run_iff (n : ℕ) (s : Sheet) :
    vector n (run n s).2 = 0 ↔ Inside n s := by
  obtain ⟨same,zero⟩ := scan_spec (n := n) s (List.range n) (fun _ m => List.mem_range.mp m)
  refine Iff.trans ?_ same
  constructor
  · intro h
    change vector n (run n s).2 ∈ hull n (run n s).1
    rw [h]
    exact (hull n (run n s).1).zero_mem
  · intro h
    funext i
    exact zero i (List.mem_range.mpr i.isLt) (vector n (run n s).2) h

def contains (q : ℕ × List (List Bool) × List Bool) : Bool :=
  (List.range q.1).all fun j => !((run q.1 q.2).2.getD j false)

theorem contains_iff (n : ℕ) (rows : List (List Bool)) (row : List Bool) :
    contains (n,rows,row) = true ↔
      vector n row ∈ Submodule.span (ZMod 2) (vector n '' {v | v ∈ rows}) := by
  refine Iff.trans ?_ (run_iff n (rows,row))
  let t := (run n (rows,row)).2
  change ((List.range n).all fun j => !(t.getD j false)) = true ↔ vector n t = 0
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have bit : t.getD i.val false = false := by
      have a := h i.val (List.mem_range.mpr i.isLt)
      simpa only [Bool.not_eq_true'] using a
    rw [Pi.zero_apply,vector,bit,if_neg Bool.false_ne_true]
  · intro eq j hj
    let i : Fin n := ⟨j,List.mem_range.mp hj⟩
    have h := congrFun eq i
    change vector n t i = 0 at h
    change (!(t.getD i.val false)) = true
    cases b : t.getD i.val false
    · rfl
    · rw [vector,b,if_pos rfl] at h
      exact (one_ne_zero h).elim

end HasseJump.Clique.Search.Probe.Elim
