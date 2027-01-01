import MathProofs.HasseJump.WeightedLedger
import MathProofs.HasseJump.AnnotationMass

/-! # A word-by-word specification for the grouped multiplicities

The sheet includes the rejecting cell. This makes the specification
total at every internal node. Only the ledger is used by the algorithm.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset
open SignedDecisions (clip)
open Sparse (Ledger)
open scoped Classical
noncomputable section

variable {A B I : Type}

def Accounts (a : Ledger A) (s : Sheet A) : Prop :=
  ∃ b : Block A, b.Correct s ∧ a.Matches b id

theorem Accounts.literal [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool)
    (val : I → A) (len : ∀ i, (bits i).length = n) (inj : Function.Injective bits) :
    Accounts (Ledger.literal n bits val) (Counter.choices bits val) :=
  ⟨_,Counter.choices_correct bits val len inj,Ledger.literal_matches n bits val id inj⟩

variable {a : Ledger A} {b : Ledger B} {s : Sheet A} {u : Sheet B}

theorem Accounts.map [DecidableEq B] (h : Accounts a s) (g : A → B) :
    Accounts (a.map g) (Block.relabel g s) := by
  obtain ⟨_,ok,matchRows⟩ := h
  exact ⟨_,ok.map g,matchRows.map g g id (fun _ => rfl)⟩

theorem Accounts.prod [DecidableEq A] [DecidableEq B] (h : Accounts a s) (k : Accounts b u) :
    Accounts (a.prod b) (Block.concat s u) := by
  obtain ⟨_,l,ml⟩ := h
  obtain ⟨_,r,mr⟩ := k
  exact ⟨_,l.prod r,ml.prod mr⟩

theorem Accounts.mass (h : Accounts a s) (p : List Bool) :
    (∑ x ∈ a.query p, x.2) ≤ 2 ^ a.width := by
  obtain ⟨_,ok,m⟩ := h
  have eq := m.eval p (fun _ => 1)
  simp only [Ledger.eval,mul_one] at eq
  rw [eq,m.width]
  exact ok.mass p

theorem Accounts.stored (h : Accounts a s) {p : List Bool} {x : A × ℕ} (hx : x ∈ a.query p) :
    ∃ bits, (bits,x.1) ∈ s := by
  obtain ⟨_,ok,m⟩ := h
  exact ok.stored p _ (m.stored hx)

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

def sheet (xs : List V) (ks : List K) (w : V × V → ℤ) : Term V K → Sheet (Cell V K)
  | .empty _ => Counter.choices (fun _ : Unit => []) (fun _ => some (start V K))
  | .leaf v i => Counter.choices Counter.leafBits (flags xs v i)
  | .paint i j t => Block.relabel
      (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t)) (sheet xs ks w t)
  | .link i j t => Block.relabel
      (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t)) (sheet xs ks w t)
  | .fork l r => Block.relabel (merge xs w l r (table xs (clip w) (.fork l r)))
      (Block.concat (Block.concat (sheet xs ks w l) (sheet xs ks w r))
        (Block.concat (Counter.panels ks) (Counter.panels ks)))

theorem accounts (xs : List V) {ks : List K} (w : V × V → ℤ)
    (all : ∀ i, i ∈ ks) (t : Term V K) :
    Accounts (book xs ks w t) (sheet xs ks w t) := by
  induction t with
  | empty i =>
    exact Accounts.literal 0 (fun _ : Unit => []) (fun _ => some (start V K))
      (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  | leaf v i =>
    refine Accounts.literal 2 Counter.leafBits (flags xs v i) (fun _ => rfl) ?_
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simp only [Counter.leafBits,List.cons.injEq] at eq
    exact Prod.ext eq.1 eq.2.1
  | paint i j t ih =>
    exact ih.map (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t))
  | link i j t ih =>
    exact ih.map (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t))
  | fork l r il ir =>
    have m : Accounts (Sparse.panel ks) (Counter.panels ks) :=
      Accounts.literal _ (cells ks) id (fun _ => by simp [cells,List.length_product])
        (Counter.cells_injective all)
    exact ((il.prod ir).prod (m.prod m)).map (merge xs w l r (table xs (clip w) (.fork l r)))

end
end HasseJump.Clique.Verifier.Weighted.Ties
