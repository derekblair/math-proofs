import HasseFindBlock
import HasseRowIndex

/-! Decode an address i*d+k with k<d. The divisor is the number of
slots for a column, or the number of slots plus coordinates for a row.
It need not agree with the degree bound used by the odometer. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

structure DecodeReady (M r : ℕ) (s : Store Reg) : Prop extends SweepReady M r s where
  rankEmpty : s (work 31) = []
  left : s (work 50) = []
  right : s (work 51) = []
  quotient : s (work 53) = []
  digits : s (work 54) = []
  tag : s (work 55) = []
  stride : s (work 56) = []

def dividend (s : Store Reg) (p d : ℕ) := s[work 55 ↦ unary p][work 56 ↦ unary d]

def splitAddress : Flow Reg :=
  .seq (Layout.divLoop (work 55) (work 56) (work 53) (work 50) (work 51) (work 52))
    (dropAll (work 56))

def splitCost (N d : ℕ) := 3*d+3 + (N*((d*(1+1)+d+2)+1+(3*d+3)+1)+1) + (d+1)

variable {M r : ℕ} {s : Store Reg}

def splitAddressTicks (a d : ℕ) := Layout.divLoopTicks a d + (d+1)

theorem splitAddressTicks_le {a d N : ℕ} (hd : 0 < d) (hi : a/d ≤ N) :
    splitAddressTicks a d ≤ splitCost N d := by
  unfold splitAddressTicks splitCost
  refine Nat.add_le_add ((Layout.divLoopTicks_le (x := a) hd).trans ?_) le_rfl
  unfold Layout.divCost
  gcongr

private theorem address_div (i : ℕ) {d k : ℕ} (hk : k < d) :
    (i*d+k) / d = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (show 0 < d by omega),Nat.div_eq_of_lt hk,Nat.zero_add]

theorem splitAddress_exact (h : DecodeReady M r s) (i d k : ℕ) (hk : k < d) :
    Runs splitAddress (dividend s (i*d+k) d)
      (s[work 55 ↦ unary k][work 53 ↦ unary i]) (splitAddressTicks (i*d+k) d) := by
  let v := dividend s (i*d+k) d
  have pos : 0 < d := by omega
  have rem : (i*d+k) % d = k := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]
  have div := Layout.divLoop_exact (X := work 55) (D := work 56) (A := work 53)
    (X' := work 50) (D' := work 51) (R := work 52) (by decide)
    (x := i*d+k) pos (s := v) rfl rfl h.left h.right
  rw [rem,address_div i hk,show v (work 53) = [] from h.quotient,List.append_nil] at div
  have clear := Layout.dropU_exact (A := work 56) (a := d)
    (s := v[work 55 ↦ unary k][work 53 ↦ unary i]) rfl
  refine (div.seq clear).congr ?_ rfl
  funext q
  by_cases hq : q = work 56
  · subst q; exact h.stride.symm
  by_cases ht : q = work 55
  · subst q; rfl
  simp [v,dividend,Function.update_apply,hq,ht]

theorem splitAddress_runs (h : DecodeReady M r s) (i N d k : ℕ) (hi : i ≤ N) (hk : k < d) :
    RunsLE splitAddress (dividend s (i*d+k) d)
      (s[work 55 ↦ unary k][work 53 ↦ unary i]) (splitCost N d) :=
  (splitAddress_exact h i d k hk).le (splitAddressTicks_le (by omega) (by rwa [address_div i hk]))

def decodeBlock : Flow Reg :=
  .seq splitAddress (.seq findBlock (dropAll (work 53)))

def decodeCost (M r d : ℕ) :=
  splitCost ((M+1)^r) d + (findCost M r + ((M+1)^r+1))

def decoded (s : Store Reg) (x : Alphabet r → ℕ) (k : ℕ) :=
  s[work 55 ↦ unary k][work 54 ↦ ulist (digitsOf x)]

def decodeBlockTicks (M r d a : ℕ) :=
  splitAddressTicks a d + (findBlockTicks M r (a/d) + (a/d+1))

theorem decodeBlockTicks_le {d a : ℕ} (hd : 0 < d) (hi : a/d ≤ (M+1)^r) :
    decodeBlockTicks M r d a ≤ decodeCost M r d :=
  Nat.add_le_add (splitAddressTicks_le hd hi)
    (Nat.add_le_add (findBlockTicks_le M r (a/d)) (Nat.add_le_add_right hi 1))

theorem decodeBlock_exact (h : DecodeReady M r s) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (d k : ℕ) (hk : k < d) :
    Runs decodeBlock (dividend s ((blocks M r).idxOf x*d+k) d) (decoded s x k)
      (decodeBlockTicks M r d ((blocks M r).idxOf x*d+k)) := by
  let i := (blocks M r).idxOf x
  let v := s[work 55 ↦ unary k][work 53 ↦ unary i]
  have ready : SweepReady M r v := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro q lo hi
    have n₁ : q ≠ 55 := by omega
    have n₂ : q ≠ 53 := by omega
    simp [v,n₁,n₂,h.scratch q lo hi]
  have split := splitAddress_exact h i d k hk
  have find := findBlock_exact ready h.rankEmpty h.left h.right h.digits x ok rfl
  have clear := Layout.dropU_exact (A := work 53) (a := i)
    (s := v[work 54 ↦ ulist (digitsOf x)]) rfl
  refine (split.seq (find.seq clear)).congr ?_ (by rw [decodeBlockTicks,address_div _ hk])
  funext q
  by_cases hq : q = work 53
  · subst q; exact h.quotient.symm
  simp [v,decoded,Function.update_apply,hq]

theorem decodeBlock_runs (h : DecodeReady M r s) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (d k : ℕ) (hk : k < d) :
    RunsLE decodeBlock (dividend s ((blocks M r).idxOf x*d+k) d) (decoded s x k)
      (decodeCost M r d) := by
  refine (decodeBlock_exact h x ok d k hk).le (decodeBlockTicks_le (by omega) ?_)
  rw [address_div _ hk]
  exact (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)

def decodeColumn : Flow Reg :=
  .seq (copyAll (work 40) (work 55) (work 50)) <|
  .seq (copyAll (work 10) (work 56) (work 50)) decodeBlock

def columnCost (M r N : ℕ) := 2*N+2 + (2*M+2 + decodeCost M r M)

def decodeColumnTicks (M r p : ℕ) := 2*p+2 + (2*M+2 + decodeBlockTicks M r M p)

theorem decodeColumnTicks_le (p : Fin (order M r)) :
    decodeColumnTicks M r p.val ≤ columnCost M r (order M r) := by
  have lt : p.val < (blocks M r).length * M := p.isLt
  have pos : 0 < M := (Nat.zero_le _).trans_lt ((columnIndex M r).symm p).1.isLt
  have rank := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have bound : p.val/M ≤ (M+1)^r := rank.le.trans (bankOrder_length _ _ _)
  have := p.isLt
  unfold decodeColumnTicks columnCost
  exact Nat.add_le_add (by omega) (Nat.add_le_add le_rfl (decodeBlockTicks_le pos bound))

theorem decodeColumn_exact (h : DecodeReady M r s) (p : Fin (order M r))
    (hp : s (work 40) = unary p.val) :
    let x := (columnIndex M r).symm p
    Runs decodeColumn s (decoded s x.2.val x.1.val) (decodeColumnTicks M r p.val) := by
  intro x
  have a := Layout.copyU_exact (X := work 40) (Y := work 55) (T := work 50)
    (by decide) (s := s) (y := 0) hp h.tag h.left rfl
  have b := Layout.copyU_exact (X := work 10) (Y := work 56) (T := work 50)
    (by decide) (s := s[work 55 ↦ unary p.val]) (x := M) (y := 0) h.bound h.stride h.left rfl
  have ok : deg x.2.val ≤ M := by simpa using x.2.property
  have run := decodeBlock_exact h x.2.val ok M x.1.val x.1.isLt
  have eq : (blocks M r).idxOf x.2.val * M + x.1.val = p.val := by
    rw [← columnIndex_val x]
    exact congrArg Fin.val ((columnIndex M r).apply_symm_apply p)
  rw [eq] at run
  exact a.seq (b.seq run)

theorem decodeColumn_runs (h : DecodeReady M r s) (p : Fin (order M r))
    (hp : s (work 40) = unary p.val) :
    let x := (columnIndex M r).symm p
    RunsLE decodeColumn s (decoded s x.2.val x.1.val) (columnCost M r (order M r)) :=
  (decodeColumn_exact h p hp).le (decodeColumnTicks_le p)

end HasseCounting.Stack.SampleSweep.SystemTables
