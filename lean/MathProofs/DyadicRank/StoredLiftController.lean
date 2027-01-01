import MathProofs.DyadicRank.StoredLiftBatch

/-! The controller pairs replies with their words in launch order.
Each output update is weighted by the collision coefficient. The bank
charge concerns installation, reloads, sweeps and reply reads only. -/
noncomputable section
namespace DyadicRank.StoredLift
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream StoredReuse.Machine
open StoredBit (partitions)
open StoredBit.Mix (mu)
variable {q w : ℕ}

def scale (a : ZMod q) (s : Updates q) : Updates q := s.map fun z => (z.1,a*z.2)

theorem scale_spec (a : ZMod q) (s : Updates q) (d : Weight q) :
    applyTo d (scale a s) = a * applyTo d s := by
  induction s with
  | nil => simp [scale,applyTo]
  | cons z s ih =>
    rcases z with ⟨j,g⟩
    change applyTo d ((j,a*g) :: scale a s) = _
    rw [applyTo,applyTo,ih]
    ring

variable (c : Plan q) (v : Weight q)

def combine : List (List ℕ) → List (Reply q) → ZMod q × Updates q
  | u :: us, z :: zs =>
    let a := mu (ZMod q) u
    let g := distribute c.n u v (requests c) z.2
    let t := combine us zs
    (a * z.1 + t.1, scale a g ++ t.2)
  | _, _ => (0,[])

def total (us : List (List ℕ)) (f : List ℕ → ZMod q) :=
  (us.map fun u => mu (ZMod q) u * f u).sum

theorem combine_spec (h : supplied c) (us : List (List ℕ)) (d : Weight q) :
    let z := combine c v us (us.map (answer c v))
    z.1 = total us (primal c v) ∧ applyTo d z.2 = total us (deriv c v d) := by
  induction us with
  | nil => simp [combine,applyTo,total]
  | cons u us ih =>
    obtain ⟨ht,hd⟩ := ih
    have he : (answer c v u).1 = primal c v u := rfl
    simp only [List.map_cons,combine,apply_append,scale_spec,one_word c h v d,
      ht,hd,he]
    simp only [total,List.map_cons,List.sum_cons,and_self]

def execute (b : Bank) (w : ℕ) :=
  combine c v (partitions c.p) (run (schedule c v) b w).answers

theorem controller [NeZero q] (h : supplied c) (b : Bank) (hq : q < 2^w)
    (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size) :
    let z := execute c v b w
    let s := schedule c v
    z.1 = total (partitions c.p) (primal c v) ∧
    (∀ d, applyTo d z.2 = total (partitions c.p) (deriv c v d)) ∧
    Ready w (run s b w).bank (blank c) c.body 0 ∧
    (run s b w).bank.size = b.size ∧
    StoredReuse.Machine.charge s b w ≤ (1 + 6*c.p.factorial)*cursor (c.body ++ blank c) := by
  obtain ⟨ha,hr,hs,hb'⟩ := run_spec (schedule c v) b hq (fits c h v) hc hb
  have he : (run (schedule c v) b w).answers = (partitions c.p).map (answer c v) := by
    rw [ha]
    simp only [schedule,List.map_map]
    rfl
  dsimp only [execute]
  rw [he]
  exact ⟨(combine_spec c v h _ v).1,fun d => (combine_spec c v h _ d).2,hr,hs,hb'⟩

end DyadicRank.StoredLift
