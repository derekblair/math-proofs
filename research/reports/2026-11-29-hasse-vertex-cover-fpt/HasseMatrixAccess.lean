import HasseRowAddress

/-! A complete finite controller for a comparison query. It
consumes two unary indices, leaves the matrix and its width intact,
clears the address and scratch, and branches on the requested bit. -/
namespace HasseCounting.Stack.Row
open HasseCounting.Stack.Mul HasseVertexCoverFPT

inductive State
  | row | across | reset | scan | back (d : Bool) | clear (d : Bool) | done (d : Bool)
  deriving Fintype, DecidableEq

variable {K : Type}

def wires : Bank (Wire K) :=
  ⟨.result,.acc,.saved,by nofun,by nofun,by nofun⟩

def query : Program (Wire K) State
  | .row => beginRow .across .scan
  | .across => advance .across .reset
  | .reset => resetWidth .row .reset
  | .scan => seekCode wires .scan .back id
  | .back d => restoreCode wires .back .clear d
  | .clear d => .take .acc fun
    | none => .jump (.done d)
    | some _ => .jump (.clear d)
  | .done _ => .halt

variable [DecidableEq K] (s : Store K)

theorem clear_trace (t : List Bool) (n a : ℕ) (d : Bool) :
    Trace query (some (.clear d)) (store s t 0 n a 0)
      (some (.done d)) (store s t 0 n 0 0) (a+1) := by
  induction a with
  | zero =>
    refine .step ?_ .refl
    simp [query,store,execute,mem,unary]
  | succ a ih =>
    refine .step ?_ ih
    simp [query,store,execute,mem,succ]

theorem query_trace (I : Input) (i j : Fin I.n) :
    let t := comparisonBits I
    let a := j.val+I.n*i.val
    let cost := i.val*(2*I.n+3)+1+(2*a+2)+(a+1)
    Trace query (some .row) (store s t i.val I.n j.val 0)
      (some (.done (I.ltTable i j))) (store s t 0 I.n 0 0) cost ∧
      cost ≤ 5*I.n*I.n+3*I.n+4 := by
  intro t a cost
  have h := address_trace .row .across .reset .scan query s t rfl rfl rfl i.val I.n j.val
  have e : bank wires (store s t 0 I.n 0 0) t (List.replicate a true) [] =
      store s t 0 I.n a 0 := by
    funext k
    cases k <;> simp [bank,wires,store,mem,unary]
  have r := (read_comparison wires (store s t 0 I.n 0 0) query
    .scan .back .clear rfl (fun _ => rfl) I i j).1
  change Trace query _ (bank wires (store s t 0 I.n 0 0) t (List.replicate a true) []) _
    (bank wires (store s t 0 I.n 0 0) t (List.replicate a true) []) (2*a+2) at r
  rw [e] at r
  have f := (h.append r).append (clear_trace s t I.n a (I.ltTable i j))
  constructor
  · rw [show cost = a+1+(2*a+2+(i.val*(2*I.n+3)+1)) by unfold cost; omega]
    exact f
  · have ha : a < I.n*I.n := (finProdFinEquiv (i,j)).isLt
    have hi := Nat.mul_le_mul_right (2*I.n+3) i.isLt.le
    unfold cost
    nlinarith

end HasseCounting.Stack.Row
