import URMPostorderGraphFrontier

/-!
Eliminate the functional array of residuals. Discovery stores just
the selected arcs in reverse order. Reading them backwards traces
the path, and replaying that path forwards reconstructs the exact
ordered residual, even when cancellation changes its first entry.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open URMSeparator VertexCut Node

/-- Trace only discovery edges pointing at the current target. -/
def path : List Edge → Node → List Edge
  | [], _ => []
  | e::es, t => if t = e.2 then path es e.1 ++ [e] else path es t

def table (es hist : List Edge) (x : Node) := (path hist x).foldl Flow.flip es

theorem extend (es hist : List Edge) (e : Edge) :
    table es (e::hist) = fun y =>
      if y = e.2 then Flow.flip (table es hist e.1) e else table es hist y := by
  funext y
  simp only [table,path]
  split <;> simp [List.foldl_append]

variable {p : Nat} {es hist : List Edge} {xs : List Node}

theorem Valid.cons {e : Edge} (h : Valid p es) (a : Fits p e.1) (b : Fits p e.2) :
    Valid p (e::es) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact ⟨a,b⟩
  · exact h x m

theorem Valid.tail {e : Edge} (h : Valid p (e::es)) : Valid p es :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Valid.erase (h : Valid p es) (e : Edge) : Valid p (es.erase e) :=
  fun x hx => h x (List.mem_of_mem_erase hx)

theorem Valid.flip (h : Valid p es) {e : Edge} (a : Fits p e.1) (b : Fits p e.2) :
    Valid p (Flow.flip es e) := (h.erase _).cons b a

theorem Valid.replay (h : Valid p es) (v : Valid p hist) :
    Valid p (hist.foldl Flow.flip es) := by
  induction hist generalizing es with
  | nil => exact h
  | cons e hist ih =>
    obtain ⟨a,b⟩ := v e List.mem_cons_self
    exact ih (h.flip a b) v.tail

theorem path_spec (h : Valid p hist) (x : Node) :
    Valid p (path hist x) ∧ (path hist x).length ≤ hist.length := by
  induction hist generalizing x with
  | nil => exact ⟨h,Nat.le_refl _⟩
  | cons e es ih =>
    rw [path,List.length_cons]
    split
    · obtain ⟨v,b⟩ := ih h.tail e.1
      refine ⟨?_,by simpa using b⟩
      intro f hf
      rcases List.mem_append.mp hf with a|a
      · exact v f a
      · exact h f (List.mem_cons.mpr (.inl (List.mem_singleton.mp a)))
    · obtain ⟨v,b⟩ := ih h.tail x
      exact ⟨v,by omega⟩

structure Search where
  hit : Bool
  todo : List Edge
  reached : List Node
  history : List Edge

def visit : Nat → List Edge → List Node → List Edge → Search
  | 0, todo, vs, h => ⟨false,todo,vs,h⟩
  | n+1, todo, vs, h =>
    match todo.find? (crossing vs) with
    | none => ⟨false,todo,vs,h⟩
    | some e =>
      if e.2 = sink then ⟨true,todo.erase e,e.2::vs,e::h⟩
      else visit n (todo.erase e) (e.2::vs) (e::h)

def result (es : List Edge) (s : Search) : List Node ⊕ List Edge :=
  if s.hit then .inr (table es s.history sink) else .inl s.reached

theorem visit_eq (n : Nat) (todo : List Edge) (fresh : sink ∉ xs) (es hist : List Edge) :
    result es (visit n todo xs hist) = Flow.explore sink n todo xs (table es hist) := by
  induction n generalizing todo xs hist with
  | zero => rw [Flow.explore,ite_eq_right fresh]; rfl
  | succ n ih =>
    rw [Flow.explore,ite_eq_right fresh,visit]
    unfold crossing
    split
    · rename_i miss
      rw [miss]
      rfl
    · rename_i e he
      rw [he]
      dsimp only
      split
      · rename_i hit
        have mem : sink ∈ e.2 :: xs := List.mem_cons.mpr (.inl hit.symm)
        rw [← extend es hist e]
        cases n <;> rw [Flow.explore,ite_eq_left mem] <;> rfl
      · rename_i miss
        rw [← extend es hist e]
        exact ih _ (by simp [Ne.symm miss,fresh]) _

def run (es : List Edge) := visit es.length es [source] []

theorem run_eq (es : List Edge) : result es (run es) = Flow.augment es source sink :=
  visit_eq _ _ (by simp) _ _

def Good (p M : Nat) (s : Search) :=
  Valid p s.todo ∧ OK p s.reached ∧ Valid p s.history ∧
    s.todo.length ≤ M ∧ s.reached.length ≤ M+1 ∧ s.history.length ≤ M

theorem addNode {x : Node} (a : Fits p x) (h : OK p xs) : OK p (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|m
  · exact a
  · exact h y m

theorem source_ok (p : Nat) : Fits p source := Nat.two_pow_pos _
theorem sink_ok (p : Nat) : Fits p sink := Nat.two_pow_pos _

private theorem visit_good {n M : Nat} (h : Valid p es) (a : OK p xs) (v : Valid p hist)
    (b : es.length = n) (d : n+xs.length ≤ M+1) (z : n+hist.length ≤ M) :
    Good p M (visit n es xs hist) := by
  induction n generalizing es xs hist with
  | zero =>
    simp only [visit,Good]
    exact ⟨h,a,v,by omega,by omega,by omega⟩
  | succ n ih =>
    rw [visit]
    split
    · simp only [Good]
      exact ⟨h,a,v,by omega,by omega,by omega⟩
    · rename_i e hit
      have m := List.mem_of_find?_eq_some hit
      obtain ⟨u,w⟩ := h e m
      have len : (es.erase e).length = n := by rw [List.length_erase_of_mem m,b]; omega
      have l := addNode w a
      have g : Valid p (e::hist) := v.cons u w
      split
      · simp only [Good]
        exact ⟨h.erase _,l,g,by omega,by simp; omega,by simp; omega⟩
      · exact ih (h.erase _) l g len (by simp; omega) (by simp; omega)

theorem run_good (h : Valid p es) : Good p es.length (run es) :=
  visit_good h (addNode (source_ok _) (by simp [OK])) (by simp [Valid]) rfl
    (Nat.le_refl _) (Nat.le_refl _)

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.extend
#print axioms URMBitRun.Graph.Residual.Valid.replay
#print axioms URMBitRun.Graph.Residual.path_spec
#print axioms URMBitRun.Graph.Residual.visit_eq
#print axioms URMBitRun.Graph.Residual.run_eq
#print axioms URMBitRun.Graph.Residual.run_good
