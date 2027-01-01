import MathProofs.HasseJump.AnnotationUnaryData
import MathProofs.HasseJump.AnnotationAddress
import MathProofs.HasseJump.AnnotationSpliceCost

/-! # Tabulating the complete book in the original address order
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

def flagsData (u : Pool) : Cube :=
  (List.range u.1).map fun i => [false,true].map fun a => [false,true].map fun b =>
    address u (initData (some (i,a,b)))

def cellsData (u : Pool) :=
  u.2.2.map fun p => (List.range u.1).map fun i =>
    (List.range u.1).map fun j => hasPair u.1 p i j

def changes (link : Bool) (u : Pool) : Cube :=
  (List.range u.1).map fun i => (List.range u.1).map fun j =>
    u.2.1.map fun s => address u (changeData link (u.1,i,j) s)

def unions (u : Pool) : List Cube :=
  u.2.1.map fun s => u.2.1.map fun t => u.2.2.map fun p => u.2.2.map fun q =>
    address u (forkData u.1 p q s t)

def fill (u : Pool) : Book :=
  let ids := (u.2.1.map (address u),u.2.2.map (panelId u))
  ((ids,address u (initData none),u.2.1.map endBit),
    (flagsData u,cellsData u),(changes false u,changes true u),unions u)

private theorem byMap {A B C : Type} {xs : List A} {ys : List B} {d : A → B}
    {f : A → C} {g : B → C} (h : xs.map d = ys) (t : ∀ x, f x = g (d x)) :
    xs.map f = ys.map g := by
  rw [← h,List.map_map,show f = g ∘ d from funext t]

private theorem byRange {k : ℕ} {A : Type} {f : ℕ → A} {g : Fin k → A}
    (t : ∀ i : Fin k, f i.val = g i) : (List.range k).map f = (List.finRange k).map g := by
  rw [← List.map_coe_finRange_eq_range,List.map_map,show f ∘ Fin.val = g from funext t]

variable (k : ℕ) [NeZero k]

theorem flagsData_eq : flagsData (pool k) =
    (List.finRange k).map fun i => [false,true].map fun a => [false,true].map fun c =>
      (reports k).addr (atom (i,a,c)) := by
  unfold flagsData
  apply byRange (k := k)
  intro i
  have eq (a b : Bool) : address (pool k) (initData (some (i.val,a,b))) =
      (reports k).addr (atom (i,a,b)) := by
    rw [address_eq,initData_eq]
    simp only [Option.map_some,portMap,colour_val,atom]
  simp only [eq]

theorem cellsData_eq : cellsData (pool k) =
    (matrices k).unique.map fun p => (List.finRange k).map fun i =>
      (List.finRange k).map fun j => p i j := by
  unfold cellsData
  apply byMap (pool_masks k)
  intro p
  apply byRange (k := k)
  intro i
  apply byRange (k := k)
  intro j
  change hasPair k p i.val j.val = _
  rw [hasPair_eq,colour_val,colour_val]

theorem paints_eq : changes false (pool k) =
    (List.finRange k).map fun i => (List.finRange k).map fun j =>
      (reports k).unique.map fun s =>
        (reports k).addr (step (Term.recode i j) (fun _ _ => false) s) := by
  unfold changes
  apply byRange (k := k)
  intro i
  apply byRange (k := k)
  intro j
  apply byMap (pool_entries k)
  intro s
  change address (pool k) (changeData false (k,i.val,j.val) s) = _
  rw [address_eq,paint_eq]

theorem links_eq : changes true (pool k) =
    (List.finRange k).map fun i => (List.finRange k).map fun j =>
      (reports k).unique.map fun s =>
        (reports k).addr (step id (fun u v => decide (u = i ∧ v = j)) s) := by
  unfold changes
  apply byRange (k := k)
  intro i
  apply byRange (k := k)
  intro j
  apply byMap (pool_entries k)
  intro s
  change address (pool k) (changeData true (k,i.val,j.val) s) = _
  rw [address_eq,link_eq]

theorem unions_eq : unions (pool k) =
    (reports k).unique.map fun s => (reports k).unique.map fun t =>
      (matrices k).unique.map fun p => (matrices k).unique.map fun q =>
        (reports k).addr (combine p q s t) := by
  unfold unions
  apply byMap (pool_entries k)
  intro s
  apply byMap (pool_entries k)
  intro t
  apply byMap (pool_masks k)
  intro p
  apply byMap (pool_masks k)
  intro q
  change address (pool k) (forkData k p q s t) = _
  rw [address_eq,forkData_eq]

theorem fill_eq : fill (pool k) = generate k := by
  have rs : (pool k).2.1.map (address (pool k)) = (reports k).unique.map (reports k).addr :=
    byMap (pool_entries k) address_eq
  have ps : (pool k).2.2.map (panelId (pool k)) = (matrices k).unique.map (matrices k).addr :=
    byMap (pool_masks k) panelId_eq
  have bs : (pool k).2.1.map endBit = (reports k).unique.map pass :=
    byMap (pool_entries k) (endBit_eq k)
  unfold fill
  rw [rs,ps,bs,address_eq,initData_eq,flagsData_eq,cellsData_eq,paints_eq,links_eq,unions_eq] <;>
    rfl

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
