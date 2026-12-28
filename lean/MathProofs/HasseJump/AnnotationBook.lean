import MathProofs.HasseJump.AnnotationCopies

/-! # Palette data for a single numerical interpreter

Only the finite transition system goes into the book. Addresses need
not agree with a particular enumeration chosen by the logic. The book
knows neither the named expression nor the order of the colour list.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Binary (Word)
attribute [local instance] rawFintype

abbrev Cube := List (List (List ℕ))
abbrev Book := ((List ℕ × List ℕ) × ℕ × Word) ×
  (Cube × List (List Word)) × (Cube × Cube) × List Cube

def triple (t : Cube) (i j a : ℕ) := ((t.getD i []).getD j []).getD a 0

def flag (b : Book) (i : ℕ) (x : Bool × Bool) :=
  triple b.2.1.1 i x.1.toNat x.2.toNat

def bit (b : Book) (p i j : ℕ) := ((b.2.1.2.getD p []).getD i []).getD j false

def unite (b : Book) (s t p q : ℕ) := triple (b.2.2.2.getD s []) t p q

structure Labels (k : ℕ) where
  rid : Report (Fin k) → ℕ
  pid : Panel (Fin k) → ℕ
  inj : Function.Injective rid
  distinct : Function.Injective pid

variable {k : ℕ}

structure Describes (l : Labels k) (b : Book) : Prop where
  reports : Copies l.rid Finset.univ.toList b.1.1.1
  panels : Copies l.pid Finset.univ.toList b.1.1.2
  empty : b.1.2.1 = l.rid (blank (Fin k))
  finalBit : ∀ s, b.1.2.2.getD (l.rid s) false = pass s
  leafBit : ∀ i : Fin k, ∀ x, flag b i.val x = l.rid (atom (i,x))
  cell : ∀ p, ∀ i j : Fin k, bit b (l.pid p) i.val j.val = p i j
  paint : ∀ i j : Fin k, ∀ s, triple b.2.2.1.1 i.val j.val (l.rid s) =
    l.rid (step (Term.recode i j) (fun _ _ => false) s)
  link : ∀ i j : Fin k, ∀ s, triple b.2.2.1.2 i.val j.val (l.rid s) =
    l.rid (step id (fun u v => decide (u = i ∧ v = j)) s)
  fork : ∀ s t p q, unite b (l.rid s) (l.rid t) (l.pid p) (l.pid q) =
    l.rid (combine p q s t)

def Good (k : ℕ) (b : Book) := ∃ l : Labels k, Describes l b

private def byFin {A : Type} (f : Fin k → A) := (List.finRange k).map f

private theorem atFin {A : Type} (f : Fin k → A) (i : Fin k) (a : A) :
    (byFin f).getD i.val a = f i := by
  have h : i.val < (List.finRange k).length := by simpa using i.isLt
  rw [byFin,getD_map _ _ h,List.getElem_finRange]

private def byBit {A : Type} (f : Bool → A) := [f false,f true]

private theorem atBit {A : Type} (f : Bool → A) (i : Bool) (a : A) :
    (byBit f).getD i.toNat a = f i := by cases i <;> rfl

private noncomputable def tab {A B : Type} [Fintype A] (f : A → B) :=
  byFin (fun i => f ((Fintype.equivFin A).symm i))

private theorem atTab {A B : Type} [Fintype A] (f : A → B) (i : A) (a : B) :
    (tab f).getD (number A i) a = f i := by
  rw [tab,number,atFin,Equiv.symm_apply_apply]

/-- The existence argument makes no machine claim about the numbering. -/
theorem exists_good (k : ℕ) : ∃ b, Good k b := by
  let R := Report (Fin k)
  let P := Panel (Fin k)
  let l : Labels k := ⟨number R,number P,number_inj R,number_inj P⟩
  let ids := ((Finset.univ : Finset R).toList.map l.rid,
    (Finset.univ : Finset P).toList.map l.pid)
  let leaves := byFin fun i : Fin k => byBit fun a => byBit fun c => l.rid (atom (i,a,c))
  let cells := tab fun p : P => byFin fun i => byFin fun j => p i j
  let paints := byFin fun i : Fin k => byFin fun j : Fin k =>
    tab fun s : R => l.rid (step (Term.recode i j) (fun _ _ => false) s)
  let links := byFin fun i : Fin k => byFin fun j : Fin k =>
    tab fun s : R => l.rid (step id (fun u v => decide (u = i ∧ v = j)) s)
  let forks := tab fun s : R => tab fun t : R => tab fun p : P => tab fun q : P =>
    l.rid (combine p q s t)
  let b : Book := ((ids,l.rid (blank (Fin k)),tab (pass (K := Fin k))),
    (leaves,cells),(paints,links),forks)
  refine ⟨b,l,Copies.image _ _,Copies.image _ _,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact fun s => atTab (pass (K := Fin k)) s false
  · intro i x
    simp only [flag,triple,b,leaves,atFin,atBit]
  · intro p i j
    simp only [bit,b,cells,l,atTab,atFin]
  · intro i j s
    simp only [triple,b,paints,l,atFin,atTab]
  · intro i j s
    simp only [triple,b,links,l,atFin,atTab]
  · intro s t p q
    simp only [unite,triple,b,forks,l,atTab]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
