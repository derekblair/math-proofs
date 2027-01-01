import URMForestColumns

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
open URMForestLift.Reduction.Output (endpoints selected)
variable {v m d : ℕ} (B : Finset (Fin v)) (H : Finset (Fin m))

/-- Interpret the two length-limited prefixes. The maps into the
padded arrays preserve the numeric index, with no lookup by name. -/
def columnIndex (z : Columns v m d) : Code (Token B.card H.card) :=
  fun i => readIndex (Fintype.card (Token B.card H.card)) (d := d+1)
    (Sum.elim (fun j (k : Fin (d+1)) => z.labels (padIndex B j) k.succ.succ)
      (fun j (k : Fin (d+1)) => z.scores (padIndex H j) k.succ) i)

def PortsValid (n : ℕ) (z : Columns v m d) :=
  ∀ j : Fin H.card, ∀ b : Bool, (readPort B.card n (z.ports b (padIndex H j))).isSome = true

def readColumns (n : ℕ) (z : Columns v m d) (ok : PortsValid B H n z) : Row B.card n H.card :=
  let port := fun j b => (readPort B.card n (z.ports b (padIndex H j))).get (ok j b)
  (fun i => z.labels (padIndex B i) 0,
   fun i => z.labels (padIndex B i) (Fin.succ 0),
   fun j => (port j false,port j true),
   fun j => z.scores (padIndex H j) 0,
   columnIndex B H z)

theorem get_port {α : Type} {o : Option α} {x : α} (h : o = some x) (ok : o.isSome = true) :
    o.get ok = x := by
  subst o
  rfl

variable (T : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (cover : Fin v → Bool) (w : Fin m → Weight) (r : Token v m → Bus (d+1))

theorem treeColumns_valid (hv : v < 2^d) (hm : m < 2^d) :
    PortsValid B t.edges (t.vertices \ B).card (treeColumns B T t cover w r).value := by
  intro i b
  have h := treeColumns_ends B T t cover w r hv hm i
  cases b with
  | false => rw [h.1] <;> rfl
  | true => rw [h.2] <;> rfl

theorem columnIndex_eq (hv : v < 2^d) (hm : m < 2^d) :
    columnIndex B t.edges (treeColumns B T t cover w r).value =
      fun i => readIndex (Fintype.card (Token B.card t.edges.card)) (r (source B t.edges i)) := by
  funext i
  cases i with
  | inl j =>
    change readIndex (Fintype.card (Token B.card t.edges.card)) (d := d+1) (fun k =>
      (treeColumns B T t cover w r).value.labels (padIndex B j) k.succ.succ) = _
    simp only [treeColumns_label B T t cover w r hv,labelWord,Fin.cases_succ] <;> rfl
  | inr j =>
    change readIndex (Fintype.card (Token B.card t.edges.card)) (d := d+1) (fun k =>
      (treeColumns B T t cover w r).value.scores (padIndex t.edges j) k.succ) = _
    simp only [treeColumns_score B T t cover w r hm,scoreWord,Fin.cases_succ] <;> rfl

/-- All five fields come from the gathered words. In particular the
occurrence flag and rank follow the same name as the two endpoints. -/
theorem readColumns_eq (hv : v < 2^d) (hm : m < 2^d) :
    readColumns B t.edges (t.vertices \ B).card (treeColumns B T t cover w r).value
      (treeColumns_valid B T t cover w r hv hm) =
    (URMForestLift.Reduction.Output.mask B T,cover ∘ B.orderEmbOfFin rfl,
     endpoints B t,selected t w,fun i =>
       readIndex (Fintype.card (Token B.card t.edges.card)) (r (source B t.edges i))) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext j
    change (treeColumns B T t cover w r).value.labels (padIndex B j) 0 = _
    rw [treeColumns_label B T t cover w r hv] <;> rfl
  · funext j
    change (treeColumns B T t cover w r).value.labels (padIndex B j) (Fin.succ 0) = _
    rw [treeColumns_label B T t cover w r hv] <;> rfl
  · funext j
    have h := treeColumns_ends B T t cover w r hv hm j
    exact Prod.ext (get_port h.1 (treeColumns_valid B T t cover w r hv hm j false))
      (get_port h.2 (treeColumns_valid B T t cover w r hv hm j true))
  · funext j
    change (treeColumns B T t cover w r).value.scores (padIndex t.edges j) 0 = _
    have flip (a : Bool) : Bool.xor a true = (!a) := by cases a <;> rfl
    simp only [treeColumns_score B T t cover w r hm,scoreWord,Fin.cases_zero,flip] <;> rfl
  · exact columnIndex_eq B T t cover w r hv hm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.get_port
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.columnIndex_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readColumns_eq
