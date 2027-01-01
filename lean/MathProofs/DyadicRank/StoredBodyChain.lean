import MathProofs.DyadicRank.StoredBodyFresh
import MathProofs.DyadicRank.StoredBodyPrice

/-! In the screened loop the next prime starts with all words of
the previous prime, including stale payloads. Run the controller once
per turn, feed the residue words, then hand the bank on. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} {q k m : ℕ}

theorem visit_congr {g h : ℕ → ℕ → ℕ × ℕ} (a : Pins.Bank k)
    (he : ∀ i < m, g i = h i) : Pins.visit g a m = Pins.visit h a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Pins.visit,Pins.visit,ih (fun i hi => he i (by omega)),he m (by omega)]

theorem turn_congr {x y : ℕ → ZMod q × ZMod q} (b B : ℕ) (f : Pins.Frame k)
    (h : ∀ i < m, x i = y i) :
    Pins.turn b k B m q x f = Pins.turn b k B m q y f := by
  unfold Pins.turn
  generalize Radix.Joint.seed b k B f.modulus q = c
  have he := visit_congr (m := m) (g := fun i a =>
    Pins.site b k f.modulus q c (x i).1.val (x i).2.val a)
    (h := fun i a => Pins.site b k f.modulus q c (y i).1.val (y i).2.val a) f.bank
    (fun i hi => by rw [h i hi])
  simp only [he]

structure State (k : ℕ) where
  bank : Bank
  result : Pins.Frame k
  transfers : ℕ

variable (f : Family s) (z : Pattern.Weight s.p s.n) (b : Bank) (w : ℕ)

def advance (q : ℕ) (r : State (wide s)) : State (wide s) :=
  let c := instanceAt f q
  let v := weights q z
  let t := StoredReuse.Machine.run (schedule c v) r.bank w
  let y := pack w s.p s.n (combine c v (partitions s.p) t.answers) t.bank
  let pair := fun (i : ℕ) => (if i = 0 then 1 else v ((i-1)/s.n,(i-1)%s.n),
    Stream.field q w y.1 i)
  ⟨y.1,Pins.turn s.digits (wide s) s.radius ((s.p+2)*s.n+1) q pair r.result,
    4*c.body.length + t.moves + y.2 + r.transfers⟩

def chain : List ℕ → State (wide s)
  | [] => ⟨b,Pins.scan s.digits (wide s) s.radius ((s.p+2)*s.n+1) (feed f z b w) [],0⟩
  | q :: qs => advance f z w q (chain qs)

theorem chain_eq (N : Pattern.Host s.n) (hw : s.digits ≤ w)
    (hc : certified f z b w N) (qs : List ℕ) (hs : ∀ q ∈ qs, q ∈ s.screened) :
    let t := chain f z b w qs
    t.bank.size = b.size ∧
      t.result = Pins.scan s.digits (wide s) s.radius ((s.p+2)*s.n+1) (feed f z b w) qs ∧
      t.transfers = (qs.map fun q => moves (instanceAt f q) (weights q z) b w).sum := by
  induction qs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨hsz,hr,hcst⟩ := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    have hq := hs q List.mem_cons_self
    letI : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
    have hw' := (s.screened_fit hq).2.2.trans_le (Nat.pow_le_pow_right (by decide) hw)
    obtain ⟨hl,_,hcur,hb⟩ := hc q hq
    let v := weights q z
    let d := (chain f z b w qs).bank
    have hd := hb.trans_eq hsz.symm
    obtain ⟨ha,ht,_⟩ := finish_spec _ v d hl hw' hcur hd
    have hm : moves (instanceAt f q) v d w = moves (instanceAt f q) v b w := by
      rw [moves,moves,round_moves _ _ hl hw' hcur hd,round_moves _ _ hl hw' hcur hb,ht,
        (finish_spec _ v b hl hw' hcur hb).2.1]
    refine ⟨ha.trans hsz,?_,congrArg₂ Nat.add hm hcst⟩
    rw [Pins.scan,← hr]
    change Pins.turn _ _ _ _ q (feed f z d w q) _ = _
    apply turn_congr
    intro i hi
    exact Prod.ext rfl (finish_eq _ v hl hw' hcur hd hb hi)

end DyadicRank.StoredBody
