import MathProofs.HasseJump.LinearSweep
import MathProofs.HasseJump.SlotSyntax
import MathProofs.HasseJump.Preprocess

/-! # A numerical postorder tape for the interval sweep

The sweep reads the sorted list from its tail. For each vertex the
indices farther down the list give exactly the vertices already placed.
The input needs only the left endpoints, the live colours and the order
matrix. Colour zero is reserved for retired vertices.
-/
namespace HasseJump.Clique.Sweep
open HasseTreedepth Param Slots.Syntax

def queue (n : ℕ) (times : List ℕ) :=
  (List.range n).mergeSort fun x y => decide (times.getD y 0 ≤ times.getD x 0)

def earlier (xs : List ℕ) (v : ℕ) :=
  xs.filter fun x => decide (xs.idxOf v < xs.idxOf x)

def neighbours (p : PosetCode) (colours : List ℕ) (v : ℕ) (xs : List ℕ) :=
  let g := entry (rowsOf p.lt)
  let key := fun x => colours.getD x 0
  ((xs.filter fun x => g v x).map fun x => (key v,key x)) ++
  ((xs.filter fun x => g x v).map fun x => (key x,key v))

def block (p : PosetCode) (colours : List ℕ) (v : ℕ) (xs : List ℕ) : Tape :=
  let i := colours.getD v 0
  [(3,i,0),(1,i,v),(2,0,0)] ++ (neighbours p colours v xs).reverse.map fun e => (4,e.1,e.2)

def write (p : PosetCode) (colours xs : List ℕ) : Tape :=
  (0,0,0) :: xs.reverse.flatMap fun v => block p colours v (earlier xs v)

def tape (p : PosetCode) (times colours : List ℕ) : Tape :=
  write p colours (queue p.N times)

private theorem write_cons (p : PosetCode) (colours xs : List ℕ) (v : ℕ) (fresh : v ∉ xs) :
    write p colours (v :: xs) = write p colours xs ++ block p colours v xs := by
  have diff (x) (hx : x ∈ xs) : v ≠ x := fun e => fresh (e.symm ▸ hx)
  have skip (x) : earlier (v :: xs) x =
      xs.filter fun y => decide ((v :: xs).idxOf x < (v :: xs).idxOf y) := by
    unfold earlier
    apply List.filter_cons_of_neg
    rw [List.idxOf_cons_self,decide_eq_true_eq]
    exact Nat.not_lt_zero _
  have first : earlier (v :: xs) v = xs := by
    rw [skip]
    refine List.filter_eq_self.mpr fun x hx => ?_
    rw [List.idxOf_cons_self,List.idxOf_cons_ne _ (diff x hx),decide_eq_true_eq]
    omega
  have rest (x) (hx : x ∈ xs) : earlier (v :: xs) x = earlier xs x := by
    rw [skip,earlier]
    refine List.filter_congr fun y hy => Bool.eq_iff_iff.mpr ?_
    rw [List.idxOf_cons_ne _ (diff x hx),List.idxOf_cons_ne _ (diff y hy),
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  rw [write,write,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,first,List.cons_append]
  apply congrArg (List.cons (0,0,0))
  apply congrArg (fun t : Tape => t ++ block p colours v xs)
  apply List.flatMap_congr
  intro x hx
  rw [rest x (List.mem_reverse.mp hx)]

section
variable {K : Type} (p : PosetCode) (A : Intervals (Fin p.N) K)
  (paint : Option K → ℕ) (colours : List ℕ)

private theorem neighbours_eq (hc : ∀ v : Fin p.N, colours.getD v.val 0 = paint (some (A.key v)))
    (v : Fin p.N) (xs : List (Fin p.N)) :
    neighbours p colours v.val (xs.map Fin.val) =
      (contacts A p.rel v xs).map (Prod.map paint paint) := by
  have read (x y : Fin p.N) : entry (rowsOf p.lt) x.val y.val = decide (p.rel x y) := by
    rw [entry_rowsOf p x.isLt y.isLt]
    exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  simp only [neighbours,contacts,List.filter_map,List.map_append,List.map_map,
    Function.comp_def,read,hc,Prod.map]

private theorem links_eq (ps : List (Option K × Option K)) (w : Term (Fin p.N) (Option K)) :
    encode Fin.val paint (Term.links ps w) = encode Fin.val paint w ++
      (ps.map (Prod.map paint paint)).reverse.map (fun e => (4,e.1,e.2)) := by
  induction ps with
  | nil => simp [Term.links]
  | cons a ps ih =>
    rw [Term.links,encode,ih]
    simp only [List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc] <;> rfl

private theorem write_eq (dead : paint none = 0)
    (hc : ∀ v : Fin p.N, colours.getD v.val 0 = paint (some (A.key v)))
    (xs : List (Fin p.N)) (nd : xs.Nodup) :
    write p colours (xs.map Fin.val) = encode Fin.val paint (compile A p.rel xs) := by
  induction xs with
  | nil => simp [write,compile,encode,dead]
  | cons v xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ne : v.val ∉ xs.map Fin.val := by
      intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact fresh ((show x = v from Fin.ext e) ▸ hx)
    rw [List.map_cons,write_cons _ _ _ _ ne,ih tail,compile,links_eq p paint]
    simp only [block,neighbours_eq p A paint colours hc,introduce,encode,
      dead,hc,List.append_assoc,List.cons_append,List.nil_append]

end

/-- Exact instruction equality, including the order of links on ties. -/
theorem tape_eq {K : Type} (p : PosetCode) (A : Intervals (Fin p.N) K)
    (paint : Option K → ℕ) (dead : paint none = 0) (times colours : List ℕ)
    (ht : ∀ v : Fin p.N, times.getD v.val 0 = A.lo v)
    (hc : ∀ v : Fin p.N, colours.getD v.val 0 = paint (some (A.key v))) :
    tape p times colours = encode Fin.val paint (emit A p.rel (List.finRange p.N)) := by
  let c := fun x y => decide (A.lo y ≤ A.lo x)
  have order : queue p.N times = ((List.finRange p.N).mergeSort c).map Fin.val := by
    rw [queue,← List.map_coe_finRange_eq_range]
    symm
    apply List.map_mergeSort
    intro x _ y _
    simp only [c,ht]
  rw [tape,order,emit]
  exact write_eq p A paint colours dead hc _
    ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _))

end HasseJump.Clique.Sweep
