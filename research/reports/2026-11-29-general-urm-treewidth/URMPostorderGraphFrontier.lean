import URMPostorderGraphResidual

/-!
First-match semantics of the residual reader. The rejected prefix is
restored without changing the order of either occurrences or endpoints.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open URMSeparator VertexCut
open Links (Tape node flat)
open Code
variable {p : Nat}

def Valid (p : Nat) (es : List Edge) := ∀ e ∈ es, Fits p e.1 ∧ Fits p e.2

def crossing (xs : List Node) (e : Edge) := decide (e.1 ∈ xs ∧ e.2 ∉ xs)

def Checks (p : Nat) (q : Query) (f : Edge → Bool) (b : Nat) :=
  ∀ (e : Edge), Fits p e.1 → Fits p e.2 → ∀ k,
    Ticks p (probe (node p e.1) (node p e.2) q k) b
      (k (f e) (node p e.1) (node p e.2) q)

theorem frontier {xs : List Node} (h : OK p xs) :
    Checks p (.cross (words p xs)) (crossing xs) (12*xs.length+4) := by
  intro e hx hy k
  have eq : crossing xs e = (decide (e.1 ∈ xs) && !decide (e.2 ∈ xs)) := by
    apply Bool.eq_iff_iff.mpr; simp [crossing]
  rw [eq]
  refine Ticks.le (Ticks.seq (lookup _ _ _ hx h) (lookup _ _ _ hy h)) (by omega)

theorem exactPair {x y : Node} (hx : Fits p x) (hy : Fits p y) :
    Checks p (.pair (node p x) (node p y)) (fun e => decide (e = (x,y))) 2 := by
  rintro ⟨a,b⟩ ha hb k
  have eq : decide ((a,b) = (x,y)) = (decide (a=x) && decide (b=y)) := by
    apply Bool.eq_iff_iff.mpr; simp
  dsimp only
  rw [eq]
  refine Ticks.seq (n := 1) (compare ha hx _) ?_
  exact compare hb hy _

abbrev Return := Bool → Tape → Tape → Tape → Query → Code

def answer (p : Nat) (q : Query) (k : Return) (pre : Tape) (es : List Edge) :
    Option Edge → Code
  | none => k false [] [] (pre ++ flat p es) q
  | some e => k true (node p e.1) (node p e.2) (pre ++ flat p (es.erase e)) q

theorem arc (x y : Node) (es : List Edge) :
    flat p ((x,y)::es) = node p x ++ (node p y ++ flat p es) := by
  rw [Links.flat_cons,List.append_assoc]

variable {b : Nat} {q : Query} {f : Edge → Bool}

private theorem seekAux (es : List Edge) (via : List Node) (k : Return)
    (h : Checks p q f b) (ok : Valid p es) :
    Ticks p (.seek (flat p es) (words p via) q k)
      (es.length*(b+9) + 2*via.length+2)
      (answer p q k (words p via.reverse) es (es.find? f)) := by
  induction es generalizing via with
  | nil =>
    refine Ticks.le (Ticks.seq (go rfl) (rewind via [] _)) (by simp; omega)
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy⟩ := ok (x,y) List.mem_cons_self
    have tail : Valid p es := fun e he => ok e (List.mem_cons_of_mem _ he)
    have start : dispatch (.seek (flat p ((x,y)::es)) (words p via) q k) =
        .jump (scan (flat p ((x,y)::es)) (words p via) q k) := rfl
    let rem := es.length*(b+9)+2*via.length+8
    refine Ticks.le (Ticks.seq (go start) (n := 1+(1+(b+rem))) ?_) ?_
    · rw [scan,arc,nonempty,ite_eq_right (by decide)]
      refine Ticks.seq (get x _ _) (n := 1+(b+rem)) ?_
      refine Ticks.seq (get y _ _) (n := b+rem) ?_
      refine Ticks.seq (h (x,y) hx hy _) (n := rem) ?_
      cases head : f (x,y) with
      | true =>
        rw [List.find?_cons_of_pos head, answer,List.erase_cons_head]
        exact (rewind via (flat p es) _).le (by unfold rem; omega)
      | false =>
        rw [List.find?_cons_of_neg (by simp [head])]
        have a := ih (y::x::via) tail
        have eq : answer p q k (words p (y::x::via).reverse) es (es.find? f) =
            answer p q k (words p via.reverse) ((x,y)::es) (es.find? f) := by
          cases hit : es.find? f with
          | none => simp [answer,words,List.reverse_cons,arc]
          | some e =>
            have ne : (x,y) ≠ e := by
              intro hh
              have := List.find?_some hit
              rw [← hh,head] at this
              contradiction
            simp [answer,words,List.reverse_cons,List.erase_cons_tail (a := e) (b := (x,y)) (by simpa using ne),arc]
        rw [eq,cons,cons] at a
        exact ((place x _ _).seq ((place y _ _).seq a)).le (by unfold rem; simp only [List.length_cons]; omega)
    · unfold rem; simp only [List.length_cons,Nat.succ_mul]; omega

theorem first (es : List Edge) (k : Return) (h : Checks p q f b) (ok : Valid p es) :
    Ticks p (.seek (flat p es) [] q k) (es.length*(b+9)+2)
      (answer p q k [] es (es.find? f)) := by
  simpa only [words,List.flatMap_nil,List.reverse_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] using seekAux es [] k h ok

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.frontier
#print axioms URMBitRun.Graph.Residual.exactPair
#print axioms URMBitRun.Graph.Residual.first
