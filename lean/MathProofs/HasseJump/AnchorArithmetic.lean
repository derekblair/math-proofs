import MathProofs.HasseJump.BitFolds

/-! # From small tagged residues to one exact quotient

Each report holds p, the label count before doubling, and the answer
modulo p. The moduli are unary. Powers, factorials and the final sum
are computed on natural leaves and can be much larger.
-/

namespace HasseJump.AnchorOrder.Arithmetic
open HasseTreedepth Param

abbrev Report := ℕ × ℕ × ℕ
abbrev Data := ℕ × ℕ × List ℕ
abbrev Rows := List (ℕ × ℕ)

/-- Totalize at the dummy tag zero, including the empty scan. -/
def modulus (p : ℕ) := p - 1 + 1

def unitPart (K p n : ℕ) := n.factorial / p^K

def decode (d : Data) (z : Report) : ℕ :=
  let p := z.1
  (p-1)^(d.1+1) * ((unitPart d.2.1 p z.2.1)^(p-2) *
    ((d.2.1.factorial * d.2.2.prod) * z.2.2)) % modulus p

def rows (d : Data) (zs : List Report) : Rows :=
  zs.map fun z => (z.1,decode d z)

def mass (xs : Rows) := (xs.map Prod.fst).prod

def term (P : ℕ) (z : ℕ × ℕ) := (P / z.1)^(z.1-1) * z.2

def join (xs : Rows) := (xs.map (term (mass xs))).sum % mass xs

def reconstruct (q : Data × List Report) :=
  join (rows q.1 q.2) / q.1.1.factorial

variable {M : CostModel}

theorem pts_decode : PTS M fun q : Data × Report => decode q.1 q.2 := by
  have k : PTS M fun q : Data × Report => q.1.1 := PTS.fst.fst'
  have K : PTS M fun q : Data × Report => q.1.2.1 := PTS.fst.snd'.fst'
  have ds : PTS M fun q : Data × Report => q.1.2.2 := PTS.fst.snd'.snd'
  have p : PTS M fun q : Data × Report => q.2.1 := PTS.snd.fst'
  have n : PTS M fun q : Data × Report => q.2.2.1 := PTS.snd.snd'.fst'
  have r : PTS M fun q : Data × Report => q.2.2.2 := PTS.snd.snd'.snd'
  have prod : BitPT M fun q : Data × Report => q.1.2.2.prod := by
    refine (BitPT.prod (f := fun _ i => i) ds (BitPT.of_pts PTS.snd)).of_eq fun q => ?_
    simp
  have u := (BitPT.factorial n).div ((BitPT.of_pts p).pow K)
  have inv := u.pow (p.sub (PTS.const 2))
  have factor := ((BitPT.factorial K).mul prod).mul (BitPT.of_pts r)
  have minus := p.sub (PTS.const 1)
  have sign := (BitPT.of_pts minus).pow (k.add (PTS.const 1))
  exact (sign.mul (inv.mul factor)).residue (minus.add (PTS.const 1))
    (fun _ => Nat.succ_pos _)

theorem pts_rows : PTS M fun q : Data × List Report => rows q.1 q.2 :=
  PTS.map (PTS.snd.fst'.pair pts_decode)

theorem mass_time : BitPT M mass :=
  BitPT.prod (f := fun (_ : Rows) (z : ℕ × ℕ) => z.1) PTS.ident (BitPT.of_pts PTS.snd.fst')

theorem join_time : BitPT M join := by
  have tag : PTS M fun q : Rows × (ℕ × ℕ) => q.2.1 := PTS.snd.fst'
  have r : PTS M fun q : Rows × (ℕ × ℕ) => q.2.2 := PTS.snd.snd'
  have a := (mass_time.pre PTS.fst).div (BitPT.of_pts tag)
  have item := (a.pow (tag.sub (PTS.const 1))).mul (BitPT.of_pts r)
  exact (BitPT.sum (f := fun xs => term (mass xs)) PTS.ident item).mod mass_time

theorem reconstruct_time : BitPT M reconstruct :=
  (join_time.pre pts_rows).div (BitPT.factorial PTS.fst.fst')

end HasseJump.AnchorOrder.Arithmetic
