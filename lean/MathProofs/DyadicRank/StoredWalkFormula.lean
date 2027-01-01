import MathProofs.DyadicRank.StoredWalkVolume
import MathProofs.DyadicRank.StoredWalkEmit

/-! A grouped branch is a sum over active endpoint pairs. Each block
uses a sum over the same bucket, with independent choices across blocks.
Only the two constants and the role weights are shared. -/
namespace DyadicRank.StoredWalk
variable {n p : Nat}

abbrev Block (p : Nat) := List (Fin p)
abbrev Blocks (p : Nat) := List (Block p)
abbrev Pair (n : Nat) := Fin n × Fin n × List (Fin n)

def jobs (N : Graph n) (x : Fin n) : List (Pair n) :=
  let b := group N x
  b.keys.map fun y => (x, y, b.mids y)

def work (N : Graph n) := (List.finRange n).flatMap (jobs N)

def base (p n : Nat) := 5 + 2 * ((p + 2) * n)
def addr (i : Fin (p+2)) (x : Fin n) := 5 + 2 * (i.val * n + x.val)

theorem addr_fit (i : Fin (p+2)) (x : Fin n) : input (base p n) (addr i x) := by
  have h := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  unfold input addr base
  omega

theorem addr_eq (i j : Fin (p+2)) (x y : Fin n) :
    addr i x = addr j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    unfold addr at h
    have he : i.val = j.val := by
      rcases Nat.lt_trichotomy i.val j.val with h' | h' | h'
      · have := Nat.mul_le_mul_right n h'
        rw [Nat.succ_mul] at this
        omega
      · exact h'
      · have := Nat.mul_le_mul_right n h'
        rw [Nat.succ_mul] at this
        omega
    rw [he] at h
    exact ⟨Fin.ext he, Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def chain {α : Type} (c : Bool) (f : α → Expr) (seed : Expr) : List α → Expr
  | [] => seed
  | a :: as => .join c (f a) (chain c f seed as)

def mono (z : Fin n) (b : Block p) :=
  chain true (fun i : Fin p => .port (addr (p := p) ⟨i.val+2, by omega⟩ z)) (.port 3) b

def choices (zs : List (Fin n)) (b : Block p) :=
  chain false (fun z => mono z b) (.port 1) zs

def ends (p : Nat) (a : Pair n) : Expr :=
  .join true (.port (addr (p := p) ⟨0, by omega⟩ a.1))
    (.port (addr (p := p) ⟨1, by omega⟩ a.2.1))

def term (bs : Blocks p) (a : Pair n) :=
  chain true (choices a.2.2) (ends p a) bs

def branch (N : Graph n) (bs : Blocks p) :=
  chain false (term bs) (.port 1) (work N)

theorem chain_fits {α : Type} {c : Bool} {f : α → Expr} {j : Nat} {e : Expr}
    (xs : List α) (h : fits j e) (hf : ∀ a, fits j (f a)) :
    fits j (chain c f e xs) := by
  induction xs with
  | nil => exact h
  | cons a xs ih => exact ⟨hf a, ih⟩

theorem branch_fits (N : Graph n) (bs : Blocks p) : fits (base p n) (branch N bs) := by
  have hz : fits (base p n) (.port 1) := by simp [fits, input, base]; omega
  have ho : fits (base p n) (.port 3) := by simp [fits, input, base]; omega
  unfold branch
  refine chain_fits _ hz fun a => ?_
  unfold term
  refine chain_fits _ ?_ fun b => ?_
  · exact ⟨addr_fit _ _, addr_fit _ _⟩
  · exact chain_fits _ hz fun z => chain_fits _ ho fun _ => addr_fit _ _

end DyadicRank.StoredWalk
