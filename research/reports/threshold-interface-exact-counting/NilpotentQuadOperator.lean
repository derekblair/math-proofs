import Std
namespace NilpotentQuadOperator

def Quad := Int × Int × Int × Int

def read (x : Quad) : Int := 2*x.1-2*x.2.1-x.2.2.1+x.2.2.2
def write (h : Int) : Quad := (h,-h,2*h,-2*h)

theorem vanish (h : Int) : read (write h) = 0 := by
  simp [read, write]
  omega

def row : List Int → List Quad → Int
  | a::as, x::xs => a*read x + row as xs
  | _, _ => 0

def apply (A : List (List Int)) (v : List Quad) : List Quad :=
  A.map (fun l => write (row l v))

theorem rowAfterWrite (a zs : List Int) :
    row a (zs.map write) = 0 := by
  induction a generalizing zs with
  | nil => rfl
  | cons c cs ih =>
    cases zs with
    | nil => rfl
    | cons z zs => simp [row, vanish, ih]

theorem mappedRowAfterWrite (a : List Int) (A : List (List Int)) (v : List Quad) :
    row a (apply A v) = 0 := by
  have h := rowAfterWrite a (A.map fun l => row l v)
  simpa [apply, List.map_map, Function.comp_def] using h

theorem squareZeroGeneral (A : List (List Int)) (v : List Quad) :
    apply A (apply A v) = List.replicate A.length (write 0) := by
  unfold apply
  have h : ∀ l : List Int, row l (A.map (fun l => write (row l v))) = 0 := by
    intro l
    exact mappedRowAfterWrite l A v
  simp only [h]
  clear h v
  induction A with
  | nil => rfl
  | cons l ls ih =>
    simp [ih, List.replicate_succ]


def shifted (z h : Int) : Quad := (z+h,z-h,z+2*h,z-2*h)
def total (x : Quad) : Int := x.1+x.2.1+x.2.2.1+x.2.2.2
def vecTotal (v : List Quad) : Int := (v.map total).sum
def full (K : Int) (A : List (List Int)) (v : List Quad) : List Quad :=
  A.map (fun l => shifted (K*vecTotal v) (row l v))

theorem readShifted (z h : Int) : read (shifted z h) = 0 := by
  simp [read, shifted]
  omega

theorem totalShifted (z h : Int) : total (shifted z h) = 4*z := by
  simp [total, shifted]
  omega

theorem rowAfterShift (a zs : List Int) (z : Int) :
    row a (zs.map (shifted z)) = 0 := by
  induction a generalizing zs with
  | nil => rfl
  | cons c cs ih =>
    cases zs with
    | nil => rfl
    | cons h hs => simp [row, readShifted, ih]

theorem rowAfterFull (a : List Int) (K : Int) (A : List (List Int)) (v : List Quad) :
    row a (full K A v) = 0 := by
  have h := rowAfterShift a (A.map fun l => row l v) (K*vecTotal v)
  simpa [full, List.map_map, Function.comp_def] using h

theorem totalAfterShift (zs : List Int) (z : Int) :
    vecTotal (zs.map (shifted z)) = 4*(zs.length : Int)*z := by
  induction zs with
  | nil => simp [vecTotal]
  | cons h hs ih =>
    simp only [vecTotal, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    rw [totalShifted, ih]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega

theorem totalAfterFull (K : Int) (A : List (List Int)) (v : List Quad) :
    vecTotal (full K A v) = 4*(A.length : Int)*(K*vecTotal v) := by
  have h := totalAfterShift (A.map fun l => row l v) (K*vecTotal v)
  simpa [full, List.map_map, Function.comp_def] using h

theorem mapConstReplicate (A : List (List Int)) (q : Quad) :
    A.map (fun _ => q) = List.replicate A.length q := by
  induction A with
  | nil => rfl
  | cons a as ih => simp [ih, List.replicate_succ]

theorem squareUniformGeneral (K : Int) (A : List (List Int)) (v : List Quad) :
    full K A (full K A v) =
      List.replicate A.length (shifted (K*(4*(A.length : Int)*(K*vecTotal v))) 0) := by
  change A.map (fun l => shifted (K * vecTotal (full K A v)) (row l (full K A v))) = _
  rw [totalAfterFull]
  simp only [rowAfterFull]
  exact mapConstReplicate A _

#print axioms vanish
#print axioms rowAfterWrite
#print axioms mappedRowAfterWrite
#print axioms squareZeroGeneral
#print axioms readShifted
#print axioms totalShifted
#print axioms rowAfterShift
#print axioms rowAfterFull
#print axioms totalAfterShift
#print axioms totalAfterFull
#print axioms mapConstReplicate
#print axioms squareUniformGeneral
end NilpotentQuadOperator
