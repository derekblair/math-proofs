import MathProofs.DyadicRank.InverseBlocks

/-! A pivot saves one child and a residual, passes the residual to
the remaining pivots, then joins with the saved inputs. The fourth
child supplies the innermost answer without an extra embedding slot. -/
noncomputable section
namespace DyadicRank.Shared.Ram.Pivot
open Matrix SevenProduct BufferStack

abbrev Child (m : ℕ) := View (2^m) → ℕ → ℕ → Mem → Mem × ℕ
abbrev Cut (m : ℕ) := Quad m → Sq ℕ (2^m)
abbrev Embed (m : ℕ) := Sq ℕ (2^m) → Quad m

variable {d m : ℕ}

def descend (K : Driver) (B q t : ℕ) (C : Child m) (cut : Cut m) (place : Embed m)
    (inner : Line (Quad m) d) (read : Sq ℕ d → Quad m) : Line (Quad m) (2^(m+1)) :=
  let child := (Line.call (d := 2^m) (inversePlan m) C).pre cut
  let next := inner.pre (fun p : Pair m × Quad m => p.2)
  child.link (fun A x => (A,place x))
    ((reduceBlock K B q t m).link (fun p v => (p,parts m v))
      (next.link (fun p y => (p.1,read y)) (joinBlock K B q t m)))

def descendValue (E : Engine) (B q t : ℕ) (cut : Cut m) (place : Embed m)
    (f : Quad m → Sq ℕ d × ℕ) (read : Sq ℕ d → Quad m) (A : Quad m) :=
  let u := inverse E B q t m (cut A)
  let X := place u.1
  let v := residual E B q t m A X
  let y := f v.1
  let w := merge E B q t m A X (read y.1)
  (flat m w.1,u.2+(v.2+(y.2+w.2)))

theorem descend_sound {S B q t : ℕ} {C : Child m}
    (hc : Line.Writes (inversePlan m) C (inverse (prepare S B q t) B q t m))
    (cut : Cut m) (place : Embed m) {inner : Line (Quad m) d}
    {f : Quad m → Sq ℕ d × ℕ} (hi : inner.Sound f) (read : Sq ℕ d → Quad m) :
    (descend (driver S B q t) B q t C cut place inner read).Sound
      (descendValue (prepare S B q t) B q t cut place f read) := by
  unfold descend
  refine Line.Sound.agree (Line.Sound.link ((Line.call_sound hc).pre cut) _
    (Line.Sound.link (reduceBlock_sound S B q t m) _
      (Line.Sound.link (hi.pre _) _ (joinBlock_sound S B q t m)))) ?_
  intro A
  simp only [Line.feed,result,descendValue,parts_flat]

def frameLine (K : Driver) (B q t m : ℕ) (C : Child m) :
    Line (Sq ℕ (2^(m+1))) (2^(m+1)) :=
  let w := (Line.call (d := 2^m) (inversePlan m) C).pre (fun A : Quad m => A.toBlocks₂₂)
  let z := descend K B q t C (fun A => A.toBlocks₂₁) (fun X => fromBlocks 0 X 0 0)
    w (fun X => fromBlocks 0 0 0 X)
  let y := descend K B q t C (fun A => A.toBlocks₁₂) (fun X => fromBlocks 0 0 X 0)
    z (parts m)
  let x := descend K B q t C (fun A => A.toBlocks₁₁) (fun X => fromBlocks X 0 0 0)
    y (parts m)
  x.pre (parts m)

set_option maxHeartbeats 1600000 in
theorem frameLine_sound {S B q t : ℕ} {C : Child m}
    (hc : Line.Writes (inversePlan m) C (inverse (prepare S B q t) B q t m)) :
    (frameLine (driver S B q t) B q t m C).Sound (inverse (prepare S B q t) B q t (m+1)) := by
  have hw := (Line.call_sound hc).pre (fun A : Quad m => A.toBlocks₂₂)
  have hz := descend_sound hc (fun A => A.toBlocks₂₁) (fun X => fromBlocks 0 X 0 0)
    hw (fun X => fromBlocks 0 0 0 X)
  have hy := descend_sound hc (fun A => A.toBlocks₁₂) (fun X => fromBlocks 0 0 X 0)
    hz (parts m)
  have hx := descend_sound hc (fun A => A.toBlocks₁₁) (fun X => fromBlocks X 0 0 0)
    hy (parts m)
  refine Line.Sound.agree (hx.pre (parts m)) ?_
  intro A
  conv_rhs => rw [inverse]
  simp only [descendValue,parts_flat]
  exact Prod.ext rfl (by dsimp only [parts]; ac_rfl)

/-- No hidden matrix slots. The four half squares interleave with
the three groups of three residual and seven join squares. -/
theorem frame_words (K : Driver) (B q t m : ℕ) (C : Child m) :
    (frameLine K B q t m C).words = 31*(2^(m+1))^2 := by
  dsimp only [frameLine,descend,reduceBlock,joinBlock,complement,Line.pre,
    Line.link,Line.words,Line.call,Line.product,Line.point]
  rw [pow_succ (2:ℕ) m,mul_pow,show (2:ℕ)^2 = 4 by decide]
  omega

def framePlan (K : Driver) (B q t m : ℕ) (C : Child m) :=
  let p := frameLine K B q t m C
  Plan.frame p.words p.plan

/-- The order of nested pushes and pops is the one charged by the
stack checker, including the interleaving of children and products. -/
theorem frame_code (K : Driver) (B q t m : ℕ) (C : Child m) :
    code (framePlan K B q t m C) = code (inversePlan (m+1)) := by
  dsimp only [framePlan]
  rw [frame_words,inversePlan]
  dsimp only [frameLine,descend,reduceBlock,joinBlock,complement,Line.pre,
    Line.link,Line.call,Line.product,Line.point]
  simp only [BufferStack.copies,code,List.append_nil,List.append_assoc]

theorem frame_peak (K : Driver) (B q t m : ℕ) (C : Child m) :
    peak (framePlan K B q t m C) = peak (inversePlan (m+1)) := by
  dsimp only [framePlan]
  rw [frame_words,inversePlan]
  dsimp only [frameLine,descend,reduceBlock,joinBlock,complement,Line.pre,
    Line.link,Line.call,Line.product,Line.point]
  simp only [BufferStack.copies,peak,Nat.max_zero,max_self]
  omega

end DyadicRank.Shared.Ram.Pivot
