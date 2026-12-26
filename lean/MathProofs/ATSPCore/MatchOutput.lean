import MathProofs.ATSPCore.Rows
import MathProofs.ATSPCore.Collect
import MathProofs.ATSPCore.PathBill

/-! Extract the cost on the active rows or return a canonical missing word on failure. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def fees (n B : ℕ) := stateCost n B + (sumFee n B (gatherFee n) + (B+2)*5)

@[macro_inline] def readout (r : Ready G B s) (h : Into (bundle B (fun x => totalPrice (w x) (R x) (s x))) G)
    (i : Lane B) : Has G 5 (fun x => packed B (reduce (w x) (R x) (s x)) i = true) := by
  cases i with
  | none =>
    exact (r.active.neg.mono (by decide : 0+1 ≤ 5)).convert fun x => by
      by_cases e : (s x).active <;> simp [packed,reduce,e]
  | some i =>
    have g := mux r.active (Has.lit G (digit 0 i)) (digits h i i.isLt)
    exact g.convert fun x => by
      by_cases e : (s x).active <;> simp [packed,reduce,e,totalPrice]

variable [Fintype V] [Emit.Enum V]
local notation "n" => Fintype.card V

@[macro_inline] def tableSolve (d : Data G b w R U)
    (price : ∀ x, Hungarian.Priced univ univ (w x) (2^b))
    (sq : ∀ x, (R x).card = (U x).card) :
    Makes G (fees n (width n b)) (Bank.of fun i : Lane (width n b) => fun x =>
      packed _ (Hungarian.solve (R x) (U x) (w x)) i = true) :=
  let load : Ready (G ∪ regs (width n b) fun x => finalState (w x) (R x) (U x) b) (width n b)
    (fun x => finalState (w x) (R x) (U x) b) := Into.right
  let tot := gatherAll (d.keep Into.left) load
  let last (i : Lane (width n b)) : Has ((G ∪ regs (width n b)
      fun x => finalState (w x) (R x) (U x) b) ∪ bundle (width n b)
      fun x => totalPrice (w x) (R x) (finalState (w x) (R x) (U x) b)) 5 (fun x =>
      packed _ (Hungarian.solve (R x) (U x) (w x)) i = true) :=
    (readout (w := w) (R := R) (s := fun x => finalState (w x) (R x) (U x) b)
      (load.trans Into.left) Into.right i).convert fun x => by
      have e : Hungarian.Priced (R x) (U x) (w x) (2^b) :=
        fun u _ v _ => price x u (mem_univ _) v (mem_univ _)
      simp only [reduce_correct e (sq x)]
  ((finalNet d price).both.trans (tot.both.trans (make _ last))).mono
    (by simp [fees,Lane,Fintype.card_option])

theorem output_safe {a : Hungarian.Table V} {D L : Finset V}
    (price : Hungarian.Priced univ univ a (2^b)) (sq : D.card = L.card) :
    Safe (width n b) (Hungarian.solve D L a) := by
  have e : Hungarian.Priced D L a (2^b) := fun u _ v _ => price u (mem_univ _) v (mem_univ _)
  rw [← reduce_correct e sq,reduce]
  split
  · exact safe_zero _
  let f := (finalState a D L b).f
  change fits (∑ x ∈ D, Hungarian.cost a x (f x)) (width n b)
  have h : |∑ x ∈ D, Hungarian.cost a x (f x)| < 2^(width n b) := calc
    _ ≤ ∑ x ∈ D, |Hungarian.cost a x (f x)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ D, (2:ℤ)^b := sum_le_sum fun x _ => price x (mem_univ _) _ (mem_univ _)
    _ = D.card * (2:ℤ)^b := by simp
    _ ≤ (n:ℤ)*2^b := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ D) (by positivity)
    _ < 2^(pathWidth n b) := headroom n b
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold width pathWidth; nlinarith)
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

end ATSPCore.Chip
