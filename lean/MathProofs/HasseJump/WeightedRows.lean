import MathProofs.HasseJump.WeightedCrossing
import MathProofs.HasseJump.AnnotationSparseReport

/-! # Scoring a run of the finite verifier

A key consists of the original finite report and the port registers.
Unary operations never charge for arcs. The fork is the only operation
that charges for a selected pair, even when its arc is added later.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset

abbrev Key (V K : Type) := Sparse.Report K × Bank V K
abbrev Row (V K : Type) := Key V K × ℕ

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def start (V K : Type) [DecidableEq K] : Row V K :=
  ((Sparse.blank K,fun _ _ => none),0)

def single (xs : List V) (v : V) (i : K) (a b : Bool) : Row V K :=
  ((Sparse.atom (i,a,b),save xs (.leaf v i) fun d =>
      if (if d then b else a) then {v} else ∅),0)

variable [Fintype K]

def liftRow (xs : List V) (t u : Term V K) (f : K → K) (p : Panel K) (z : Row V K) :
    Row V K :=
  ((Sparse.step f p z.1.1,save xs u (load t z.1.2)),z.2)

def paintRow (xs : List V) (i j : K) (t : Term V K) :=
  liftRow xs t (.paint i j t) (recode i j) (fun _ _ => false)

def linkRow (xs : List V) (i j : K) (t : Term V K) :=
  liftRow xs t (.link i j t) id (fun a b => decide (a = i ∧ b = j))

def joinRow (xs : List V) (w : V × V → ℕ) (l r : Term V K)
    (a b : Row V K) (p q : Panel K) : Row V K :=
  ((Sparse.combine p q a.1.1 b.1.1,keep xs l r a.1.2 b.1.2 p q),
    a.2 + b.2 + toll w l r a.1.2 b.1.2 p q)

/-- A derivation before pruning. Its script and name map are proof data. -/
inductive Draw (xs : List V) (w : V × V → ℕ) :
    Term V K → (X : Type) → (X → V) → Script K X → Row V K → Prop where
  | empty (i : K) : Draw xs w (.empty i) Empty Empty.elim .empty (start V K)
  | leaf (v : V) (i : K) (a b : Bool) :
      Draw xs w (.leaf v i) Unit (fun _ => v) (.leaf (i,a,b)) (single xs v i a b)
  | paint {t X f s z} (i j : K) : Draw xs w t X f s z →
      Draw xs w (.paint i j t) X f (.unary (recode i j) (fun _ _ => False) s)
        (paintRow xs i j t z)
  | link {t X f s z} (i j : K) : Draw xs w t X f s z →
      Draw xs w (.link i j t) X f (.unary id (rect true i j) s) (linkRow xs i j t z)
  | fork {l r X Y f g s t a b} (p q : Panel K) :
      Draw xs w l X f s a → Draw xs w r Y g t b →
      Draw xs w (.fork l r) (X ⊕ Y) (Sum.elim f g) (.fork (request p) (request q) s t)
        (joinRow xs w l r a b p q)

variable {xs : List V} {w : V × V → ℕ} {t : Term V K} {X : Type} {f : X → V}
  {s : Script K X} {z : Row V K}

theorem Draw.parse (h : Draw xs w t X f s z) : ∃ bits, Spells [] t bits X f s := by
  induction h with
  | empty i => exact ⟨_,.empty i⟩
  | leaf v i a b => exact ⟨_,.leaf v i a b⟩
  | paint i j _ ih => exact ⟨_,.paint i j ih.choose_spec⟩
  | link i j _ ih => exact ⟨_,.link i j ih.choose_spec⟩
  | fork p q _ _ il ir => exact ⟨_,.fork p q il.choose_spec ir.choose_spec⟩

theorem draw_of_parse (xs : List V) (w : V × V → ℕ) {ks : List K} {bits : List Bool}
    (h : Spells ks t bits X f s) : ∃ z, Draw xs w t X f s z := by
  induction h with
  | empty i => exact ⟨_,.empty i⟩
  | leaf v i a b => exact ⟨_,.leaf v i a b⟩
  | paint i j _ ih => exact ⟨_,.paint i j ih.choose_spec⟩
  | link i j _ ih => exact ⟨_,.link i j ih.choose_spec⟩
  | fork p q _ _ il ir => exact ⟨_,.fork p q il.choose_spec ir.choose_spec⟩

theorem Draw.report (h : Draw xs w t X f s z) : Sparse.read z.1.1 = Script.run s := by
  induction h with
  | empty i => exact Sparse.read_blank K
  | leaf v i a b => exact Sparse.read_atom (i,a,b)
  | paint i j _ ih =>
    have eq : request (fun _ _ : K => false) = (fun _ _ => False) := by
      funext a b
      simp [request]
    simp only [paintRow,liftRow,Sparse.read_step,ih,eq,Script.run]
  | link i j _ ih =>
    have eq : request (fun a b => decide (a = i ∧ b = j)) = rect true i j := by
      funext a b
      simp [request,rect]
    simp only [linkRow,liftRow,Sparse.read_step,ih,eq,Script.run]
  | fork p q _ _ il ir => simp only [joinRow,Sparse.read_combine,il,ir,Script.run]

end HasseJump.Clique.Verifier.Weighted
