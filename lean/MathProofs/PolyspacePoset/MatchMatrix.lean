import MathProofs.PolyspacePoset.MatchPass

/-! Matrix entries as delimited unary matrixFlags. An out-of-range
read returns zero. On a pair of vertices the row-major offset
is always within the input, including after a change of scope. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

theorem read_any {X : Type} {W : Scope X} {l : X → List ℕ} {i : X → ℕ}
    (s : Span W l) (k : Makes W i) : Makes W (fun x => nth (l x) (i x)) := by
  have a : Tests W (fun _ _ => true) := fun _ _ _ => Makes.const _ 1
  have t := s.len.sum (fun x => selectTerm (l x) (fun _ => true) (i x)) (by
    intro b hb
    have d := binding hb (fun x => (l x).length)
    have j := s.len.index b
    have v := s.read d j (fun z => z.2.isLt)
    have rank := ((s.pull d).take j (fun z => z.2.isLt.le)).count (p := fun _ _ => true) (a.pull d)
    exact (rank.matchesNat (k.pull d)).cond v (.zero _))
  exact t.eq (fun x => by rw [select_rule]; simp)

structure Sample where
  n : ℕ
  data : Fin (n*n) → Bool
  order : PartialOrder (Point (shape n))
  dec : @DecidableLT (Point (shape n)) order.toLT
  reads : @Reads n false (inputBits n data) (shape n) order

def Vertex (s : Sample) := Point (shape s.n)

instance (s : Sample) : DecidableEq (Vertex s) := inferInstanceAs (DecidableEq (Point (shape s.n)))
instance (s : Sample) : PartialOrder (Vertex s) := s.order
instance (s : Sample) : DecidableLT (Vertex s) := s.dec

def points (s : Sample) : List (Vertex s) := numbered (shape s.n)
def vertexKey (s : Sample) : Keying (Vertex s) where
  code a := a.index.val+1
  pos _ := Nat.succ_pos _
  inj := by
    rintro ⟨x⟩ ⟨y⟩ h
    have e : x = y := Fin.ext (Nat.succ.inj h)
    subst y
    rfl

def matrixBits (s : Sample) := (List.finRange (s.n*s.n)).map s.data
def matrixFlags (s : Sample) := (matrixBits s).map Bool.toNat
def flagTape (s : Sample) := fieldsOf ((matrixFlags s).map Nat.succ)
def lessKey (s : Sample) (i j : ℕ) :=
  decide (0 < nth (matrixFlags s) ((i-1)*s.n+(j-1)))
def adjacentKey (s : Sample) (i j : ℕ) := lessKey s i j || lessKey s j i

theorem less_key (s : Sample) (x y : Vertex s) :
    lessKey s ((vertexKey s).code x) ((vertexKey s).code y) = true ↔ x < y := by
  have g := s.reads x y
  have a : axis false x y < (matrixFlags s).length := by
    simpa [matrixFlags,matrixBits] using axis_lt false x y
  change decide (0 < nth (matrixFlags s) (axis false x y)) = true ↔ _
  rw [nth_eq a]
  refine Iff.trans ?_ g
  rw [inputBits,extendData,dite_eq_left (axis_lt false x y)]
  simp [matrixFlags,matrixBits,Bool.toNat]
  split <;> simp_all

theorem adjacent_key (s : Sample) (x y : Vertex s) :
    adjacentKey s ((vertexKey s).code x) ((vertexKey s).code y) = comparable x y := by
  apply Bool.eq_iff_iff.mpr
  simp [adjacentKey,less_key,comparable]

end PolyspacePoset.Store.Physical.Builder
