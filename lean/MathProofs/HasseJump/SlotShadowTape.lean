import MathProofs.HasseJump.SlotSyntax
import MathProofs.HasseJump.SlotCorrect

/-! # Removing shadowed links in one reverse scan

Each pending subtree owns a row-major mask of the links promised by
its ancestors. A fork duplicates the mask. A paint pulls both indices
back. Kept instructions are prepended, restoring postorder.
-/
namespace HasseJump.Clique.Slots.Syntax.Shadows
open Binary (Word)
open Machine (cell square)

abbrev State := List Word × Tape

def repaint (k : ℕ) (f : Word) (i j : ℕ) :=
  square k fun a b => cell k f (Term.recode i j a) (Term.recode i j b)

def insertPair (k : ℕ) (f : Word) (i j : ℕ) :=
  square k fun a b => cell k f a b || (decide (a = i) && decide (b = j))

def pending (k : ℕ) (fs : List Word) (p : OpCode) :=
  let f := fs.getD 0 []
  bif decide (p.1 = 2) then f :: f :: fs.tail else
  bif decide (p.1 = 3) then repaint k f p.2.1 p.2.2 :: fs.tail else
  bif decide (p.1 = 4) then insertPair k f p.2.1 p.2.2 :: fs.tail else fs.tail

def emit (k : ℕ) (s : State) (p : OpCode) :=
  bif decide (p.1 = 4) && cell k (s.1.getD 0 []) p.2.1 p.2.2 then s.2 else p :: s.2

def step (k : ℕ) (s : State) (p : OpCode) : State :=
  (pending k s.1 p,emit k s p)

def scan (k : ℕ) (xs : Tape) : State := xs.foldl (step k) ([[]],[])

def normalize (q : ℕ × Tape) : ℕ × Tape := (q.1,(scan q.1 q.2.reverse).2)

end HasseJump.Clique.Slots.Syntax.Shadows
