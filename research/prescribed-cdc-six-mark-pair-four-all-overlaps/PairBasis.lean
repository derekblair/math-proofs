import Lean
namespace SisterPairBasis

structure Data where
  loads : List Nat
  off : Nat
  on : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def hues (xs : List Nat) := (List.range 4).filter xs.contains
def palB (x : Nat) := [0,2,1,3][x]!
def palC (x : Nat) := [0,3,1,2][x]!

def fork (a b : Data) : Data :=
 {loads := hues (a.loads.flatMap (fun x =>
                    b.loads.flatMap (fun y => [palB x ^^^ palC y, palC x ^^^ palB y]))),
  off := min 4 (min (a.off+b.off) (1+a.on+b.on)),
  on := min 4 (min (a.on+b.on) (1+a.off+b.off))}

def firstLeaf : Data := ⟨[1],1,0⟩
def secondLeaf : Data := ⟨[0],0,1⟩
def cherry : Data := fork firstLeaf secondLeaf
def repeatFirst : Data := fork cherry firstLeaf
def repeatSecond : Data := fork cherry secondLeaf
def basis := [firstLeaf,secondLeaf,cherry,repeatFirst,repeatSecond]

theorem literal_seeds :
    cherry = ⟨[2,3],1,1⟩ ∧
    repeatFirst = ⟨[0,2,3],2,1⟩ ∧
    repeatSecond = ⟨[1,2,3],1,2⟩ := by decide

theorem complete_k_free_algebra :
    basis.all (fun a => basis.all (fun b =>
      let z := fork a b
      basis.contains z || z.loads == [0,1,2,3])) = true := by decide

inductive Tree where
  | first
  | second
  | node : Tree → Tree → Tree

def eval : Tree → Data
  | .first => firstLeaf
  | .second => secondLeaf
  | .node a b => fork (eval a) (eval b)

def periodSomewhere : Tree → Bool
  | .first | .second => false
  | .node a b => (eval (.node a b)).loads == [0,1,2,3] ||
                 periodSomewhere a || periodSomewhere b

/-- Exact typed two-mark closure for a rooted tree of unrestricted depth. -/
theorem arbitrary_tree_basis (t : Tree) (h : periodSomewhere t = false) :
    basis.contains (eval t) = true := by
  induction t with
  | first => decide
  | second => decide
  | node a b iha ihb =>
    simp only [periodSomewhere, Bool.or_eq_false_iff] at h
    have h1 := iha h.1.2
    have h2 := ihb h.2
    have hmem1 := List.contains_iff_mem.mp h1
    have hmem2 := List.contains_iff_mem.mp h2
    have cl := List.all_eq_true.mp complete_k_free_algebra (eval a) hmem1
    have q := List.all_eq_true.mp cl (eval b) hmem2
    have hh : ((fork (eval a) (eval b)).loads == [0,1,2,3]) = false := h.1.1
    simpa [eval, hh] using q

#print axioms SisterPairBasis.arbitrary_tree_basis
#print axioms SisterPairBasis.literal_seeds
#print axioms SisterPairBasis.complete_k_free_algebra
end SisterPairBasis
