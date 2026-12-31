import MathProofs.DyadicRank.StoredOperandProbe
import MathProofs.DyadicRank.StoredBuildStencils

/-! Read a terminated incidence list backwards in mathematical
order, forwards in memory. The right fold emits its first literal
before the scan. A hit appends a single summand to the stream. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Arena (Word)
open Batch (bits)
open StoredLayer (Token tokens)
open StoredCoeff (digits digits_spec)
open StoredBuild (applyRow screen)
open StoredPath (Heap PanelAt)
open Route (Input panel)
open MomentStream (Reads readWord readWord_eq inputCost)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} {n b q A u H k t : ℕ} {s : Heap} {m a : Bank} {N : Input n}
variable {xs ys : List (Fin n)} {f : Fin n → ZMod q}

def extend (b : ℕ) (x : I) (acc : List (Token I)) : Option ℕ → List (Token I)
  | none => acc
  | some v => acc ++ [.up] ++ digits b v ++ [.up,.leaf x,.join true,.join false]

def row (A u b : ℕ) (d m a : Bank) (g : Fin n → I) :
    ℕ → Option (Word H) → List (Token I) → List (Token I) × ℕ
  | 0, _, acc => (acc,0)
  | t+1, c, acc =>
    let r := readWord n a c
    match r.1 with
    | none => (acc,r.2.2+1)
    | some x =>
      let z := probe A u b d m x
      let y := row A u b d m a g t r.2.1 (extend b (g x) acc z.1)
      (y.1,r.2.2+1+z.2+y.2)

def rowTokens (b : ℕ) (f : Fin n → ZMod q) (g : Fin n → I) (xs l : List (Fin n)) :=
  tokens (applyRow (screen l xs.toFinset) (fun x => .leaf (g x))
    (fun x => StoredDigit.numeral b (f x).val))

theorem extend_eq (b : ℕ) (f : Fin n → ZMod q) (g : Fin n → I)
    (xs l : List (Fin n)) (x : Fin n) :
    extend b (g x) (rowTokens b f g xs l) (if x ∈ xs then some (f x).val else none) =
      rowTokens b f g xs (x::l) := by
  by_cases h : x ∈ xs <;>
    simp [rowTokens,applyRow,screen,extend,h,Tape.Formula.collect,tokens,(digits_spec I b (f x).val).1,
      List.append_assoc]

def rate (A H n b : ℕ) := inputCost H (bits n)+1+guardFee A n+cell n b

set_option maxHeartbeats 1200000 in
theorem row_spec (hp : PanelAt A s (panel N xs ys).1 u) (hi : Image b xs f m)
    (g : Fin n → I) (l w : List (Fin n)) (hr : Reads H a k (StoredHead.line l))
    (ht : l.length < t) :
    let z := row A u b s.mem m a g t (addr H k) (rowTokens b f g xs w)
    z.1 = rowTokens b f g xs (l.reverse ++ w) ∧
      z.2 ≤ (l.length+1)*rate A H n b := by
  induction l generalizing k t w with
  | nil =>
    change Reads H a k [(none : Option (Fin n))] at hr
    obtain ⟨he,_⟩ := readWord_eq hr
    cases t with
    | zero => omega
    | succ t =>
      simp only [row,he,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,Nat.one_mul]
      exact ⟨by trivial,by unfold rate; omega⟩
  | cons x l ih =>
    change Reads H a k (some x :: StoredHead.line l) at hr
    obtain ⟨he,hw⟩ := readWord_eq hr
    obtain ⟨hz,hc⟩ := probe_spec hp hi x
    have hq : inputCost H (bits n)+1+(probe A u b s.mem m x).2 ≤ rate A H n b := by
      unfold rate
      split at hc <;> omega
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨hv,hf⟩ := ih (x::w) hw (Nat.lt_of_succ_lt_succ ht)
      simp only [row,he,hz,extend_eq,List.reverse_cons,List.append_assoc,
        List.singleton_append,hv,List.length_cons]
      rw [Nat.succ_mul (l.length+1),Nat.add_comm _ (rate A H n b)]
      exact ⟨by trivial,Nat.add_le_add hq hf⟩

end DyadicRank.StoredOperand
