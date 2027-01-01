import MathProofs.DyadicRank.Weighted
import MathProofs.DyadicRank.Moments
import MathProofs.DyadicRank.Bicliques

/-! One traversal for a list of stored kernels. Each oriented sibling
cut reads its two groups directly from those stores. The leaf test
implements the convention on endpoint collisions. -/
noncomputable section
namespace DyadicRank.Hier
open Finset
variable {V I K : Type} [CommRing K] [DecidableEq V]

def count (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) :
    (d : ℕ) → List V → (I → Store V K d) → K
  | 0, vs, a =>
    rect (fun x y => if diag = true ∨ x ≠ y then
      u x * v y * (ks.map fun i => a i x y).prod else 0) vs.toFinset vs.toFinset
  | d+1, vs, a =>
    let l := left vs
    let r := right vs
    count R diag ks u v d l (fun i => (a i).ll) +
    count R diag ks u v d r (fun i => (a i).rr) +
    rectangle R (ks.map fun i => (a i).lr) l.toFinset r.toFinset u v +
    rectangle R (ks.map fun i => (a i).rl) r.toFinset l.toFinset u v

def summand (diag : Bool) (ks : List I) (u v : V → K) (A : I → Kernel V K) (x y : V) :=
  if diag = true ∨ x ≠ y then u x * v y * (ks.map fun i => A i x y).prod else 0

private theorem cross_eq (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K)
    (A : I → Kernel V K) (a : I → Strip V K) (s t : Finset V) (hj : Disjoint s t)
    (h : ∀ i, ∀ x ∈ s, ∀ y ∈ t, entry (a i) x y = A i x y) :
    rectangle R (ks.map a) s t u v = rect (summand diag ks u v A) s t := by
  rw [rectangle_eq, rect]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  have hn : x ≠ y := fun e => disjoint_left.mp hj hx (e ▸ hy)
  simp only [summand, ite_eq_left (Or.inr hn), point, List.map_map, Function.comp_def,
    fun i => h i x hx y hy]

theorem count_eq (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K)
    (A : I → Kernel V K) (d : ℕ) (vs : List V) (a : I → Store V K d)
    (hn : vs.Nodup) (h : ∀ i, Holds (A i) d vs (a i)) :
    count R diag ks u v d vs a = rect (summand diag ks u v A) vs.toFinset vs.toFinset := by
  induction d generalizing vs with
  | zero =>
    rw [count, rect, rect]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [summand, fun i => h i x hx y hy]
  | succ d ih =>
    obtain ⟨hl,hr,hj⟩ := shores hn
    simp only [count]
    rw [ih _ _ hl (fun i => (h i).1), ih _ _ hr (fun i => (h i).2.1),
      cross_eq _ _ _ _ _ A _ _ _ hj (fun i => (h i).2.2.1),
      cross_eq _ _ _ _ _ A _ _ _ hj.symm (fun i => (h i).2.2.2), partition vs]
    simp only [rect, sum_union hj, sum_add_distrib]
    ring

variable [Fintype V]

def run (o : Order V) (N : V → List V) (R : ℕ) (diag : Bool)
    (ks : List (List (V → ℚ))) (u v : V → ℚ) :=
  let a := Sparse.build N (depth o) o.vertices
  count R diag ks u v (depth o) o.vertices (stored o a)

theorem run_eq (o : Order V) (N : V → List V) (R : ℕ) (diag : Bool)
    (ks : List (List (V → ℚ))) (u v : V → ℚ) :
    run o N R diag ks u v = dyadic o diag (ks.map (path (Sparse.host N))) u v := by
  rw [run, dyadic_eq]
  have e := count_eq R diag ks u v (fun ws i j => path (Sparse.host N) ws i j) _ _ _ o.nodup
    (fun ws => stored_ok _ _ _ ws (Sparse.build_ok _ _ _))
  rw [o.covers] at e
  simpa only [rect, summand, entries, List.map_map, Function.comp_def] using e

theorem raw_parallel (o : Order V) (N : V → List V) (R : ℕ) (u v : V → ℚ) {p : ℕ}
    (ws : Fin p → List (V → ℚ)) :
    run o N R true (List.ofFn ws) u v =
    ∑ x, ∑ y, u x * v y *
      ∑ f : (i : Fin p) → Fin (ws i).length → V, ∏ i, walk (Sparse.host N) (ws i) x y (f i) := by
  rw [run_eq, List.map_ofFn]
  exact parallel_literal o (Sparse.host N) u v ws

def inject (o : Order V) (N : V → List V) (R : ℕ) (u v : V → ℚ) {p : ℕ}
    (w : Fin p → V → ℚ) :=
  sieve p w (fun zs => run o N R false (zs.map (fun z => [z])) u v)

theorem inject_eq (o : Order V) (N : V → List V) (R : ℕ) (u v : V → ℚ) {p : ℕ}
    (w : Fin p → V → ℚ) :
    inject o N R u v w = biclique o (fun x => (N x).toFinset) u v w := by
  have he : Sparse.host N = adj (fun x => (N x).toFinset) := by
    ext x y
    simp [Sparse.host, adj]
  simp only [inject, biclique, run_eq, he, List.map_map, Function.comp_def, twoSteps]

theorem raw_biclique (o : Order V) (N : V → List V) (R : ℕ) (hn : ∀ x, x ∉ N x)
    (u v : V → ℚ) {p : ℕ} (w : Fin p → V → ℚ) :
    inject o N R u v w = ∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin p → V, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0 := by
  rw [inject_eq, biclique_literal _ _ (by simpa using hn)]
  simp only [List.mem_toFinset]

end DyadicRank.Hier
