import MathProofs.DyadicRank.StoredWalkTable
import MathProofs.DyadicRank.StoredWalkJet

/-! Expand one block at a time for the specification only. One choice
writes the same middle image at all the sites of the block. Distinct
blocks are allowed to choose the same middle image. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

abbrev Site (p n : Nat) := Fin (p+2) × Fin n
abbrev Word (p n : Nat) := List (Site p n)

def load (f : Site p n → Jet) (j : Nat) : Jet :=
  if j = 1 then Jet.zero else if j = 3 then Jet.one else
  let k := (j-5)/2
  if h : k/n < p+2 ∧ k%n < n then f (⟨k/n,h.1⟩, ⟨k%n,h.2⟩) else Jet.zero

theorem load_site (f : Site p n → Jet) (i : Fin (p+2)) (x : Fin n) :
    load f (addr i x) = f (i, x) := by
  have h : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hd : (i.val * n + x.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hm := Nat.mul_add_mod_of_lt (a := i.val) x.isLt
  have he : (addr i x - 5) / 2 = i.val * n + x.val := by unfold addr; omega
  have h₁ : addr i x ≠ 1 := by unfold addr; omega
  have h₃ : addr i x ≠ 3 := by unfold addr; omega
  simp [load, h₁, h₃, he, hd, hm]

def role (i : Fin p) : Fin (p+2) := ⟨i.val+2, by omega⟩
def tags (z : Fin n) (b : Block p) : Word p n := b.map fun i => (role i, z)

def assignments (a : Pair n) : Blocks p → List (Word p n)
  | [] => [[(⟨0, by omega⟩, a.1), (⟨1, by omega⟩, a.2.1)]]
  | b :: bs => a.2.2.flatMap fun z => (assignments a bs).map (tags z b ++ ·)

def words (N : Graph n) (bs : Blocks p) :=
  (work N).flatMap fun a => assignments a bs

theorem mono_eval (f : Site p n → Jet) (z : Fin n) (b : Block p) :
    eval Jet.op (load f) (mono z b) = Jet.prod f (tags z b) := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    unfold mono tags at ih ⊢
    rw [chain, eval, eval, load_site, ih]
    rfl

theorem choice_eval (f : Site p n → Jet) (zs : List (Fin n)) (b : Block p) :
    eval Jet.op (load f) (choices zs b) =
      Jet.sum (fun z => Jet.prod f (tags z b)) zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    unfold choices at ih ⊢
    rw [chain, eval, mono_eval, ih]
    rfl

theorem term_eval (f : Site p n → Jet) (a : Pair n) (bs : Blocks p) :
    eval Jet.op (load f) (term bs a) = Jet.sum (Jet.prod f) (assignments a bs) := by
  induction bs with
  | nil =>
    simp [term, ends, chain, eval, load_site, Jet.op, assignments, Jet.sum, Jet.prod,
      Jet.plus, Jet.times, Jet.zero, Jet.one]
  | cons b bs ih =>
    unfold term at ih ⊢
    rw [chain, eval, choice_eval, ih, Jet.op, Jet.sum_times, assignments, Jet.sum_flat]
    simp only [Jet.prepend]

theorem branch_eval (f : Site p n → Jet) (N : Graph n) (bs : Blocks p) :
    eval Jet.op (load f) (branch N bs) = Jet.sum (Jet.prod f) (words N bs) := by
  unfold branch words
  rw [Jet.sum_flat]
  induction work N with
  | nil => rfl
  | cons a as ih => rw [chain, eval, term_eval, ih, Jet.sum]; rfl

end DyadicRank.StoredWalk
