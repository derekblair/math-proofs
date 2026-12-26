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

theorem splitAddress_runs (h : DecodeReady M r s) (i N d k : ℕ) (hi : i ≤ N) (hk : k < d) :
    RunsLE splitAddress (dividend s (i*d+k) d)
      (s[work 55 ↦ unary k][work 53 ↦ unary i]) (splitCost N d) := by
  let v := dividend s (i*d+k) d
  have pos : 0 < d := by omega
  have rem : (i*d+k) % d = k := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]
  have quo : (i*d+k) / d = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hk,Nat.zero_add]
  have div := Layout.divLoop_runs (X := work 55) (D := work 56) (A := work 53)
    (X' := work 50) (D' := work 51) (R := work 52) (by decide)
    (x := i*d+k) pos (s := v) rfl rfl h.left h.right
  rw [rem,quo,show v (work 53) = [] from h.quotient,List.append_nil] at div
  have clear := Layout.dropU_runs (A := work 56) (a := d)
    (s := v[work 55 ↦ unary k][work 53 ↦ unary i]) rfl
  refine (div.seq clear).congr rfl ?_ ?_
  · funext q
    by_cases hq : q = work 56
    · subst q; exact h.stride.symm
    by_cases ht : q = work 55
    · subst q; rfl
    simp [v,dividend,Function.update_apply,hq,ht]
  · unfold Layout.divCost splitCost
    rw [quo]
    gcongr

def decodeBlock : Flow Reg :=
  .seq splitAddress (.seq findBlock (dropAll (work 53)))

def decodeCost (M r d : ℕ) :=
  splitCost ((M+1)^r) d + (findCost M r + ((M+1)^r+1))

def decoded (s : Store Reg) (x : Alphabet r → ℕ) (k : ℕ) :=
  s[work 55 ↦ unary k][work 54 ↦ ulist (digitsOf x)]

theorem decodeBlock_runs (h : DecodeReady M r s) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (d k : ℕ) (hk : k < d) :
    RunsLE decodeBlock (dividend s ((blocks M r).idxOf x*d+k) d) (decoded s x k)
      (decodeCost M r d) := by
  let i := (blocks M r).idxOf x
  let v := s[work 55 ↦ unary k][work 53 ↦ unary i]
  have le : i ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)
  have ready : SweepReady M r v := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro q lo hi
    have n₁ : q ≠ 55 := by omega
    have n₂ : q ≠ 53 := by omega
    simp [v,n₁,n₂,h.scratch q lo hi]
  have split := splitAddress_runs h i _ d k le hk
  have find := findBlock_runs ready h.rankEmpty h.left h.right h.digits x ok rfl
  have clear := Layout.dropU_runs (A := work 53) (a := i)
    (s := v[work 54 ↦ ulist (digitsOf x)]) rfl
  refine (split.seq (find.seq clear)).congr rfl ?_ (by unfold decodeCost; omega)
  funext q
  by_cases hq : q = work 53
  · subst q; exact h.quotient.symm
  simp [v,decoded,Function.update_apply,hq]

def decodeColumn : Flow Reg :=
  .seq (copyAll (work 40) (work 55) (work 50)) <|
  .seq (copyAll (work 10) (work 56) (work 50)) decodeBlock

def columnCost (M r N : ℕ) := 2*N+2 + (2*M+2 + decodeCost M r M)

theorem decodeColumn_runs (h : DecodeReady M r s) (p : Fin (order M r))
    (hp : s (work 40) = unary p.val) :
    let x := (columnIndex M r).symm p
    RunsLE decodeColumn s (decoded s x.2.val x.1.val) (columnCost M r (order M r)) := by
  intro x
  have a := Layout.copyU_runs (X := work 40) (Y := work 55) (T := work 50)
    (by decide) (s := s) (y := 0) hp h.tag h.left rfl
  have b := Layout.copyU_runs (X := work 10) (Y := work 56) (T := work 50)
    (by decide) (s := s[work 55 ↦ unary p.val]) (x := M) (y := 0) h.bound h.stride h.left rfl
  have ok : deg x.2.val ≤ M := by simpa using x.2.property
  have run := decodeBlock_runs h x.2.val ok M x.1.val x.1.isLt
  have eq : (blocks M r).idxOf x.2.val * M + x.1.val = p.val := by
    rw [← columnIndex_val x]
    exact congrArg Fin.val ((columnIndex M r).apply_symm_apply p)
  rw [eq] at run
  exact (a.seq (b.seq run)).mono (by unfold columnCost; have := p.isLt; omega)

end HasseCounting.Stack.SampleSweep.SystemTables
