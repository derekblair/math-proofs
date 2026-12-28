import MathProofs.HasseJump.AnnotationInterpreter

/-! # Specializing the numerical reader to an expression

A line contains a destination, two source keys and two literal words.
A block selects literal, product or copy semantics and so determines
which fields are live. The interpreter has no book, colours or names.
The square of the colour-list length is retained for the two offsets.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open Binary (Word)
open CountProgram.Guarded (allows)
open Circuit (guardBits)
open Slots.Syntax (OpCode)

abbrev Line := Key × (Key × Key) × Word × Word
abbrev Block := ℕ × List Line
abbrev Config := (List Key × ℕ) × ℕ × Word

def blankKeys : Key × Key := ((0,0),(0,0))

def atomLine (u : Key) (p : Word) : Line := (u,blankKeys,p,[])

def copies (g : List Key) (t : Cube) (i j : ℕ) : List Line :=
  g.map fun u => (transform t i j u,(u,u),[],[])

def products (b : Book) (cs : List ℕ) (g : List Key) : List Line :=
  let ps := b.1.1.2
  ((g.product g).product (ps.product ps)).map fun z =>
    (mergeKey b z,z.1,bits b cs z.2.1,bits b cs z.2.2)

noncomputable def emit (e : Context) (a : OpCode) : Block :=
  let b := e.1
  let i := tint e.2.1 a.2.1
  let j := tint e.2.1 a.2.2
  (a.1,
    bif decide (a.1 = 0) then
      (Finset.univ : Finset Unit).toList.map fun _ => atomLine (b.1.2.1,0) []
    else bif decide (a.1 = 1) then
      (Finset.univ : Finset (Bool × Bool)).toList.map fun z =>
        atomLine (flag b i z,z.2.toNat) (Counter.leafBits z)
    else bif decide (a.1 = 2) then products b e.2.2.1 (keys e)
    else bif decide (a.1 = 3) then copies (keys e) b.2.2.1.1 i j
    else copies (keys e) b.2.2.1.2 i j)

def config (e : Context) : Config :=
  ((keys e,square e.2.2.1),e.2.2.2.2)

def cell (xs : Sheet) (u : Key) : Word :=
  ((xs.filter fun x => decide (x.1 = u)).getD 0 ((0,0),[])).2

def literal (w : Word) (o : ℕ) (p : Word) : Word :=
  [allows w (guardBits o p)]

def evaluate (c : Config) (s : Pile) (a : Block) : Sheet :=
  let r := s.2.getD 0 []
  let l := s.2.getD 1 []
  let d := c.2.1
  let w := c.2.2
  bif decide (a.1 ≤ 1) then
    a.2.map fun z => (z.1,literal w s.1 z.2.2.1)
  else bif decide (a.1 = 2) then
    bif decide (2 ≤ s.2.length) then
      a.2.map fun z => (z.1,CountWord.times d
        (CountWord.times d (cell l z.2.1.1) (cell r z.2.1.2))
        (CountWord.times d (literal w s.1 z.2.2.1) (literal w (s.1 + c.1.2) z.2.2.2)))
    else []
  else bif decide (1 ≤ s.2.length) then a.2.map fun z => (z.1,cell r z.2.1.1)
  else []

def step (c : Config) (s : Pile) (a : Block) : Pile :=
  (s.1 + delta c.1.2 a.1,pack c.2.1 c.1.1 (evaluate c s a) :: keep s.2 a.1)

/-- A grid may repeat a key. All copies store the same coefficient. -/
def Realizes (g : List Key) (xs : Sheet) :=
  ∃ f : Key → Word, xs = g.map fun u => (u,f u)

private theorem first (f : Key → Word) (g : List Key) {u : Key} (hu : u ∈ g) :
    cell (g.map fun v => (v,f v)) u = f u := by
  induction g with
  | nil => simp at hu
  | cons v vs ih =>
    by_cases h : v = u
    · subst v
      simp [cell]
    · have hit := ih ((List.mem_cons.mp hu).resolve_left (Ne.symm h))
      simpa [cell,h] using hit

theorem Realizes.read {g : List Key} {xs : Sheet} (h : Realizes g xs) :
    (g.map fun u => (u,cell xs u)) = xs := by
  obtain ⟨f,rfl⟩ := h
  apply List.map_congr_left
  intro u hu
  rw [first f g hu]

theorem pack_realizes (d : ℕ) (g : List Key) (xs : Sheet) :
    Realizes g (pack d g xs) :=
  ⟨fun u => collect d xs fun v => decide (v = u),rfl⟩

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
