import URMPostorderGraphHistory

/-!
Bit traces for discovery, backtracking, and reversal of each path
occurrence. Lengths below are in units of a single node transfer.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open URMSeparator VertexCut Node
open Links (Tape node flat)
open Code
variable {p n M : Nat} {es hist : List Edge} {xs : List Node} {x y : Node}

theorem idle (s : Code) : Ticks p s 0 s :=
  ⟨0,Nat.zero_le _,.nil _⟩

theorem forget (x : Node) (k : Code) :
    Ticks p (clear (node p x) k) 2 k :=
  dropTape (n := 1) _ _ (by simp [Links.length_node])

theorem double (x : Node) (a : Tape) (k : Tape → Tape → Code) :
    Ticks p (dup (node p x) a k) 2 (k (node p x) (node p x ++ a)) :=
  copy (n := 1) _ _ _ (by simp [Links.length_node])

theorem removeWords (xs : List Node) (k : Code) (b : xs.length ≤ n) :
    Ticks p (clear (words p xs) k) (n+1) k :=
  dropTape _ _ (by rw [length]; exact Nat.mul_le_mul_right _ b)

theorem flatLen (es : List Edge) (b : es.length ≤ n) : (flat p es).length ≤ 2*n*(p+2) := by
  rw [Links.flat_length, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)

theorem removeArcs (es : List Edge) (k : Code) (b : es.length ≤ n) :
    Ticks p (clear (flat p es) k) (2*n+1) k :=
  dropTape _ _ (flatLen _ b)

def issue (p : Nat) (s : Search) (k : Bool → Tape → Tape → Tape → Tape → Code) :=
  k s.hit (flat p s.todo) (words p s.reached) (flat p s.history) (node p sink)

def allowance (M : Nat) := M*(12*(M+1)+4+9)+10

theorem discovery (h : Valid p es) (a : OK p xs) (size : es.length = n)
    (room : n+xs.length ≤ M+1) (pos : 0 < xs.length) (k : Bool → Tape → Tape → Tape → Tape → Code) :
    Ticks p (.walk (flat p es) (words p xs) (flat p hist) (node p sink) k)
      ((n+1)*allowance M) (issue p (visit n es xs hist) k) := by
  induction n generalizing xs es hist with
  | zero =>
    have e := List.length_eq_zero_iff.mp size
    subst es
    unfold allowance
    refine Ticks.le (Ticks.seq (go rfl) (first [] _ (frontier a) h)) ?_
    simp
  | succ n ih =>
    have budget : es.length*(12*xs.length+4+9)+10 ≤ allowance M := by
      have one : es.length ≤ M := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul one (by omega)) _
    rw [visit,Nat.succ_mul]
    refine Ticks.le (Ticks.seq (go rfl)
      (Ticks.seq (first es _ (frontier a) h) (n := (n+1)*allowance M+5) ?_)) (by omega)
    cases found : es.find? (crossing xs) with
    | none => exact (idle _).le (Nat.zero_le _)
    | some e =>
      obtain ⟨x,y⟩ := e
      have m := List.mem_of_find?_eq_some found
      obtain ⟨hx,hy⟩ := h _ m
      rw [answer,List.nil_append]
      refine Ticks.le (Ticks.seq (compare hy (sink_ok _) _)
        (Ticks.seq (double y _ _) (Ticks.seq (place y _ _)
          (Ticks.seq (place x _ _) (n := (n+1)*allowance M) ?_)))) (by omega)
      by_cases hit : y = sink
      · simp only [hit,decide_true,ite_true,issue,cons,arc]
        exact (idle _).le (Nat.zero_le _)
      · simp only [hit,decide_false,Bool.false_eq_true,ite_false]
        have len : (es.erase (x,y)).length = n := by
          rw [List.length_erase_of_mem m,size]; omega
        have z := ih (hist := (x,y)::hist) (h.erase _) (addNode hy a) len
          (by rw [List.length_cons]; omega) (by simp)
        rw [cons,arc] at z
        exact z

/-- Follow only the parents on the target path. The remaining register
holds the root reached by this backwards walk. -/
def root : List Edge → Node → Node
  | [], t => t
  | e::es, t => root es (if t = e.2 then e.1 else t)

theorem backtrack (h : Valid p hist) (t : Node) (ok : Fits p t)
    (o : Tape) (k : Tape → Tape → Code) :
    Ticks p (.back (node p t) (flat p hist) o k) (9*hist.length+1)
      (k (node p (root hist t)) (flat p (path hist t) ++ o)) := by
  induction hist generalizing o t with
  | nil => exact go rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy⟩ := h _ List.mem_cons_self
    rw [arc,List.length_cons,path,root]
    refine Ticks.le (Ticks.seq (go rfl) (n := 9*es.length+9) ?_) (by omega)
    rw [tracePath,nonempty,ite_eq_right (by decide)]
    refine Ticks.le (Ticks.seq (get x _ _) (Ticks.seq (get y _ _)
      (Ticks.seq (compare hy ok _) (n := 9*es.length+6) ?_))) (by omega)
    by_cases eq : t = y
    · subst t
      simp only [decide_true,ite_true,Links.flat_append,arc,List.append_assoc]
      have z := ih h.tail x hx (node p x ++ (node p y ++ o))
      refine Ticks.le (Ticks.seq (forget _ _) (Ticks.seq (place y _ _)
        (Ticks.seq (double x _ _) z))) (by omega)
    · simp only [eq,Ne.symm eq,decide_false,Bool.false_eq_true,ite_false]
      refine Ticks.le (Ticks.seq (forget _ _) (Ticks.seq (forget _ _) (ih h.tail t ok o)))
        (by omega)

private theorem findPair (es : List Edge) (e : Edge) :
    es.find? (fun z => decide (z = e)) = if e ∈ es then some e else none := by
  split
  · rename_i h
    cases hit : es.find? (fun z => decide (z = e)) with
    | none => exact False.elim (List.find?_eq_none.mp hit e h (by simp))
    | some f =>
      have eq := List.find?_some hit
      exact congrArg some (of_decide_eq_true eq)
  · rename_i h
    apply List.find?_eq_none.mpr
    intro z hz
    simp only [decide_eq_true_eq]
    exact fun he => h (he ▸ hz)

theorem reverseOne (h : Valid p es) (hx : Fits p x) (hy : Fits p y)
    (o : Tape) (k : Tape → Code) :
    Ticks p (augment (flat p es) (node p x ++ (node p y ++ o)) k)
      (es.length*11+10)
      (.push (flat p (Flow.flip es (x,y))) o k) := by
  rw [augment,nonempty,ite_eq_right (by decide)]
  refine Ticks.le (Ticks.seq (get x _ _) (Ticks.seq (get y _ _)
    (Ticks.seq (first es _ (exactPair hx hy) h) (n := 6) ?_))) (by omega)
  rw [findPair,Flow.flip,arc]
  split
  · rw [answer,List.nil_append]
    refine Ticks.seq (n := 4) (forget x _) ?_
    refine Ticks.seq (n := 2) (forget y _) ?_
    refine Ticks.seq (n := 1) (place x _ _) ?_
    exact place y _ _
  · rename_i miss
    rw [answer,List.nil_append,List.erase_of_not_mem miss]
    refine Ticks.seq (n := 4) (dropTape (n := 1) [] _ (by simp)) ?_
    refine Ticks.seq (n := 2) (dropTape (n := 1) [] _ (by simp)) ?_
    refine Ticks.seq (n := 1) (place x _ _) ?_
    exact place y _ _

/-- Each call processes one path edge. A reversed copy goes at the
front and just the first forward copy is erased. -/
theorem pushPath (h : Valid p es) (v : Valid p hist)
    (room : es.length+hist.length ≤ M) (k : Tape → Code) :
    Ticks p (.push (flat p es) (flat p hist) k) (hist.length*(M*11+11)+1)
      (k (flat p (hist.foldl Flow.flip es))) := by
  induction hist generalizing es with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact go rfl
  | cons e hist ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy⟩ := v _ List.mem_cons_self
    have rem : (Flow.flip es (x,y)).length+hist.length ≤ M := by
      have le : (es.erase (x,y)).length ≤ es.length := List.length_erase_le
      rw [Flow.flip,List.length_cons]
      rw [List.length_cons] at room
      omega
    rw [arc,List.foldl_cons,List.length_cons,Nat.succ_mul]
    refine Ticks.le (Ticks.seq (go rfl) (Ticks.seq (reverseOne h hx hy _ _)
      (ih (h.flip hx hy) v.tail rem))) ?_
    omega

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.discovery
#print axioms URMBitRun.Graph.Residual.backtrack
#print axioms URMBitRun.Graph.Residual.reverseOne
#print axioms URMBitRun.Graph.Residual.pushPath
