import MathProofs.PrototypeMotifs.Ports

/-! One keyed aggregation per elimination. Each host vertex emits a
single weight indexed by the code and the value at its leading field.
The rest of each key can then be recovered by unary table lookups. -/
namespace PrototypeMotifs
open Finset
noncomputable section
variable {V : Type} [LinearOrder V] {n : ℕ}

def targetKey (s : List (Tie V n)) (y : Fin n → V) (i : Fin s.length) :=
  (s.get i).dst (y (s.get i).i)

theorem tests_eq (x : V) (y : Fin n → V) (s : List (Tie V n)) :
    tests x y s = test (key s x = targetKey s y) := by
  unfold tests
  by_cases e : key s x = targetKey s y
  · rw [test,ite_eq_left e]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ite_eq_left (congrFun e i)
  · rw [test,ite_eq_right e,List.prod_eq_zero_iff]
    obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
    exact List.mem_map.mpr ⟨s.get i,List.get_mem _ i,ite_eq_right h⟩

variable [Fintype V] (A : Fields V) (w : ℕ) (s : List (Tie V n))

def wiring (c : Code s.length w) : Term V n :=
  let a := s.get c.1
  List.ofFn fun j : Fin s.length =>
    .same a.i (s.get j).i (fun v => decode A w (a.dst v) (c.2 j)) (s.get j).dst

def obeys (c : Code s.length w) (y : Fin n → V) : Prop :=
  ∀ j, decode A w (targetKey s y c.1) (c.2 j) = targetKey s y j

open scoped Classical

theorem wiring_eq (c : Code s.length w) (y : Fin n → V) :
    evalT y (wiring A w s c) = test (obeys A w s c y) := by
  unfold evalT wiring
  by_cases e : obeys A w s c y
  · rw [test,ite_eq_left e]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact ite_eq_left (e j)
  · rw [test,ite_eq_right e,List.prod_eq_zero_iff]
    obtain ⟨j,h⟩ := not_forall.mp e
    apply List.mem_map.mpr
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ite_eq_right h⟩

theorem aligned (r : ready A w) (p : Tied A s) (h : 0 < s.length)
    (x : V) (y : Fin n → V) (c : Code s.length w) (ec : code A w s h x = c) :
    key s x = targetKey s y ↔
      key s x c.1 = targetKey s y c.1 ∧ obeys A w s c y := by
  subst c
  constructor
  · intro e
    refine ⟨congrFun e _,?_⟩
    unfold obeys
    rw [← e]
    exact recover_key r p h x
  · rintro ⟨e,t⟩
    funext j
    rw [← recover_key r p h x j,e]
    exact t j

/-- Group by a short code and a single vertex. The two filters describe
the fibres of one index, constructed by accumulating the input records. -/
def bin (h : 0 < s.length) (f : V → ℤ) (c : Code s.length w) (v : V) : ℤ :=
  ∑ x ∈ univ.filter (fun x => code A w s h x = c), if key s x c.1 = v then f x else 0

def compile (h : 0 < s.length) (f : V → ℤ) (c : Code s.length w) : Term V n :=
  let a := s.get c.1
  .localW a.i (fun u => bin A w s h f c (a.dst u)) :: wiring A w s c

theorem compile_eq (r : ready A w) (p : Tied A s) (h : 0 < s.length)
    (f : V → ℤ) (y : Fin n → V) :
    ∑ c, evalT y (compile A w s h f c) = ∑ x, f x * tests x y s := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := code A w s h)
    (fun _ _ => mem_univ _ ) (fun x => f x * tests x y s)]
  apply sum_congr rfl
  intro c _
  unfold compile
  dsimp only
  rw [consT,wiring_eq]
  change bin A w s h f c (targetKey s y c.1) * _ = _
  rw [bin,sum_mul]
  apply sum_congr rfl
  intro x a
  have eq := aligned A w s r p h x y c (mem_filter.mp a).2
  rw [tests_eq]
  unfold test
  by_cases l : key s x c.1 = targetKey s y c.1 <;>
    by_cases b : obeys A w s c y <;> simp [eq,l,b]

def emit (p : Parts V n) : Poly V n :=
  if h : 0 < p.ties.length then
    (univ : Finset (Code p.ties.length w)).toList.map
      fun c => compile A w p.ties h p.w c ++ p.rest
  else
    [.fixed (∑ x, p.w x) :: p.rest]

theorem emit_eq (r : ready A w) (p : Parts V n) (q : Tied A p.ties) (y : Fin n → V) :
    evalP y (emit A w p) = ∑ x, p.w x * tests x y p.ties * evalT y p.rest := by
  unfold emit evalP
  rw [← sum_mul]
  split
  next h =>
    rw [List.map_map,sum_map_toList]
    simp only [Function.comp_apply,appT,← sum_mul,compile_eq A w _ r q h]
  next h =>
    have z := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp [z,tests,Gate.val]

end
end PrototypeMotifs
