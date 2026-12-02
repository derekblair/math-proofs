import AllOddFibres
import HamiltonFiberMaskSpec

namespace HamiltonFiberPublishedBridge
open HamiltonFiberListSpec

/-- Literally the separately published array recursion, with no change to its computation. -/
theorem countFrom_eq (neigh : Array (List Nat)) (root x mask fuel : Nat) :
    AllOddFibres.countFrom neigh root x mask fuel =
      HamiltonFiberMaskSpec.countFrom (fun i => neigh[i]!) root x mask fuel := by
  induction fuel generalizing x mask with
  | zero => rfl
  | succ fuel ih =>
    simp only [AllOddFibres.countFrom, HamiltonFiberMaskSpec.countFrom, ih]

/-- The exact graph presentation appearing in the published fibre counter. -/
def edges (R A B C : List Nat) (u v z : Nat) : List AllOddFibres.Edge :=
  let a := AllOddFibres.colour A B u
  let b := AllOddFibres.colour A B v
  AllOddFibres.cyc R ++ AllOddFibres.near (AllOddFibres.part A B C a) u ++
    AllOddFibres.near (AllOddFibres.part A B C b) v ++
    AllOddFibres.near (AllOddFibres.part A B C (3-a-b)) z

def rows (n : Nat) (E : List AllOddFibres.Edge) : Array (List Nat) :=
  ((List.range n).map (fun x => (List.range n).filter (AllOddFibres.adj E x))).toArray

theorem rows_nodup (n : Nat) (E : List AllOddFibres.Edge) (i : Nat) :
    ((rows n E)[i]!).Nodup := by
  by_cases hi : i < n
  · have hib : i < (rows n E).size := by simpa [rows] using hi
    rw [getElem!_pos (rows n E) i hib]
    simpa [rows] using List.nodup_range.filter (AllOddFibres.adj E i)
  · have hib : ¬i < (rows n E).size := by simpa [rows] using hi
    rw [getElem!_neg (rows n E) i hib]
    exact List.nodup_nil

theorem mem_row_iff (n : Nat) (E : List AllOddFibres.Edge) (x y : Nat) :
    y ∈ (rows n E)[x]! ↔ x < n ∧ y < n ∧ AllOddFibres.adj E x y = true := by
  by_cases hx : x < n
  · have hxb : x < (rows n E).size := by simpa [rows] using hx
    rw [getElem!_pos (rows n E) x hxb]
    simp [rows, hx]
  · have hxb : ¬x < (rows n E).size := by simpa [rows] using hx
    rw [getElem!_neg (rows n E) x hxb]
    change y ∈ ([] : List Nat) ↔ _
    simp [hx]

theorem fibreCount_eq_generic (R A B C : List Nat) (u v z : Nat) :
    AllOddFibres.fibreCount R A B C u v z =
      HamiltonFiberMaskSpec.countFrom (fun i => (rows R.length (edges R A B C u v z))[i]!)
        u v (((1 <<< R.length) - 1) - (1 <<< u) - (1 <<< v)) (R.length-2) := by
  unfold AllOddFibres.fibreCount
  apply countFrom_eq

/-- Public fibre count is the cardinality of declarative rooted Hamilton traversals.
    The explicit initial-edge hypothesis is required because the numeric DFS starts
    *after* traversing that edge. In the published table it is a red edge. -/
noncomputable def fibreCount_equiv (R A B C : List Nat) (u v z : Nat)
    (hu : u < R.length) (hv : v < R.length) (hne : u ≠ v)
    (hAdj : AllOddFibres.adj (edges R A B C u v z) u v = true) :
    Fin (AllOddFibres.fibreCount R A B C u v z) ≃
      {L : List Nat // RootedOn
        (fun x y => x < R.length ∧ y < R.length ∧
          AllOddFibres.adj (edges R A B C u v z) x y = true)
        u v (List.range R.length) L} := by
  rw [fibreCount_eq_generic]
  let E := edges R A B C u v z
  let N := fun i : Nat => (rows R.length E)[i]!
  have hN : ∀ i, (N i).Nodup := rows_nodup R.length E
  have hmem : v ∈ N u := (mem_row_iff R.length E u v).mpr ⟨hu, hv, hAdj⟩
  have hr : (fun x y => y ∈ N x) =
      (fun x y => x < R.length ∧ y < R.length ∧ AllOddFibres.adj E x y = true) :=
    funext fun x => funext fun y => propext (mem_row_iff R.length E x y)
  have e := HamiltonFiberMaskSpec.initial_count_equiv N hN R.length u v hu hv hne hmem
  rw [hr] at e
  exact e

/-- The initial-edge premise is automatic for a row indexed by a red edge. -/
noncomputable def fibreCount_red_equiv (R A B C : List Nat) (u v z : Nat)
    (hu : u < R.length) (hv : v < R.length) (hne : u ≠ v)
    (hR : (u,v) ∈ AllOddFibres.cyc R) :
    Fin (AllOddFibres.fibreCount R A B C u v z) ≃
      {L : List Nat // RootedOn
        (fun x y => x < R.length ∧ y < R.length ∧
          AllOddFibres.adj (edges R A B C u v z) x y = true)
        u v (List.range R.length) L} := by
  apply fibreCount_equiv R A B C u v z hu hv hne
  have hE : (u,v) ∈ edges R A B C u v z := by
    simp [edges, hR]
  exact List.any_eq_true.mpr ⟨(u,v), hE, by simp⟩

#print axioms countFrom_eq
#print axioms rows_nodup
#print axioms fibreCount_equiv
#print axioms fibreCount_red_equiv
end HamiltonFiberPublishedBridge
