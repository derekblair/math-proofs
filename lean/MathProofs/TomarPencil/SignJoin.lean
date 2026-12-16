import MathProofs.TomarPencil.SignWide
import MathProofs.TomarPencil.SignAllowed

/-! Joining the three vertical anchors. A row of signs needs nine
bits after direction zero is made positive at every site. Consecutive
rows in a possible array must form a directed edge. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def row (i : ℕ) (p : Cell) (d : Col) : Bool :=
  if d = 0 then false else i.testBit (3*p.2.val+d.val-1)

def triple (a b c : ℕ) : Paint := fun p d =>
  if p.1 = 0 then row a p d else if p.1 = 1 then row b p d else row c p d

def rowId (S : Paint) (u : Ix) : ℕ :=
  bitPattern (fun i => S (u,modI (i/3)) (side (modI i))) 9

theorem row_bound (S u) : rowId S u < 512 := by
  change _ < 2^9
  apply Nat.lt_pow_two_of_testBit
  intro i b
  rw [Bool.eq_false_iff,ne_eq,rowId,bitPattern,listed,List.mem_filter,List.mem_range]
  exact fun h => Nat.not_lt.mpr b h.1

theorem unpack_rows (S : Paint) (s : ∀ p, S p (0 : Col) = false) :
    triple (rowId S 0) (rowId S 1) (rowId S 2) = S := by
  have eq (p : Cell) (d) : row (rowId S p.1) p d = S p d := by
    by_cases a : d = 0
    · simp [a,row,s]
    have t : ∀ y : Ix, ∀ d : Col, d ≠ 0 → 3*y.val+d.val-1 < 9 ∧
        modI ((3*y.val+d.val-1)/3) = y ∧ side (modI (3*y.val+d.val-1)) = d := by decide
    obtain ⟨k,h,e⟩ := t p.2 d a
    rw [row,ite_eq_right a,rowId,bit_pattern k,h,e]
  funext p d
  rw [← eq p d]
  rcases three p.1 with h|h|h <;> simp [triple,h]

def rot (u : Ix) : Frame := ⟨fun p => (p.1+u,p.2),id,id,fun _ => false⟩
theorem rot_ok : ∀ i, (rot i).Ok := by decide +kernel

def lower (i : ℕ) := encode (localSign (triple 0 i 0))
def upper (j : ℕ) := encode (fun p d =>
  if p.1 = 2 then row j (old p) (channel p d) else false)

theorem vertical (a b c) : encode (localSign (triple a b c)) = lower b ^^^ upper c := by
  unfold lower upper
  rw [← encode_join]
  congr 1
  funext p d
  rcases three p.1 with h|h|h
  · simp [localSign,join,h]
  · simp [localSign,join,triple,old,h,row]
  have t (x y : Bool) : (x ^^ y) = (y ^^ x) := Bool.xor_comm _ _
  have z (x d) : row 0 x d = false := by simp [row]
  simp only [localSign,join,h,old,triple,z]
  simp [t]

structure Graph where
  left : Word
  right : Word
  out : Word
  into : Word

def Graph.matchRows (G : Graph) := every (fun i =>
  (G.left i == lower i) && (G.right i == upper i)) 512

def Graph.test (G : Graph) (a : ℕ) := every (fun b =>
  (depth (G.left a ^^^ G.right b) != 0) ||
    (((G.out a >>> b) % 2 == 1) && ((G.into b >>> a) % 2 == 1))) 512

def Graph.Ok (G : Graph) : Prop := G.matchRows = true ∧ ∀ a < 512, G.test a = true

def Graph.Edge (G : Graph) (a b : ℕ) :=
  (G.out a).testBit b = true ∧ (G.into b).testBit a = true

theorem Graph.edge {G : Graph} (g : G.Ok) {a b c} (p : Possible (localSign (triple a b c)))
    (i : b < 512) (j : c < 512) : G.Edge b c := by
  have h := p.allowed
  have x (v) (e : v < 512) := Eq.mp (Bool.and_eq_true _ _) (every_at g.1 e)
  rw [vertical,← beq_iff_eq.mp (x b i).1,← beq_iff_eq.mp (x c j).2] at h
  have e := every_at (g.2 b i) j
  simp only [h,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,Nat.add_zero] at e
  exact e

theorem Graph.cycle {G : Graph} (g : G.Ok) {a b c} (p : Candidate (triple a b c))
    (i : a < 512) (j : b < 512) (k : c < 512) : G.Edge a b ∧ G.Edge b c ∧ G.Edge c a := by
  have first : (rot 2).change (triple a b c) = triple c a b := by
    funext q d
    rcases three q.1 with h|h|h <;> simp [Frame.change,rot,triple,h] <;> rfl
  have last : (rot 1).change (triple a b c) = triple b c a := by
    funext q d
    rcases three q.1 with h|h|h <;> simp [Frame.change,rot,triple,h] <;> rfl
  have mid : (rot 0).change (triple a b c) = triple a b c := by
    funext q d; simp [Frame.change,rot]
  have u := p.possible (rot_ok 2)
  have v := p.possible (rot_ok 0)
  have w := p.possible (rot_ok 1)
  rw [first] at u
  rw [mid] at v
  rw [last] at w
  exact ⟨Graph.edge g u i j,Graph.edge g v j k,Graph.edge g w k i⟩

end TomarPencil.Uniform.Sign
