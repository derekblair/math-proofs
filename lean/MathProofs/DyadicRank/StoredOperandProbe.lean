import MathProofs.DyadicRank.StoredOperandScatter
import MathProofs.DyadicRank.StoredCoeffDigits

/-! Resolve a vertex against the directory at the cut where its
factor was created. The presence bit gates the physical read. A
miss is distinct from a hit on a zero coefficient. -/
noncomputable section
namespace DyadicRank.StoredOperand
open StoredPath (Heap PanelAt lookup lookup_spec)
open StoredLayer (Token tokens)
open StoredCoeff (digits digits_spec)
open Route (Input panel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n b q A u : ℕ} {s : Heap} {m : Bank} {N : Input n}
variable {xs ys : List (Fin n)} {f : Fin n → ZMod q}

def guardFee (A n : ℕ) := (Route.height n+3)*StoredTrie.node A + 1

def probe (A u b : ℕ) (d m : Bank) (x : Fin n) : Option ℕ × ℕ :=
  let t := lookup A d u x
  if t.1.1 then
    let a := read b m x
    (some a.1,t.2+1+a.2)
  else (none,t.2+1)

theorem probe_spec (hp : PanelAt A s (panel N xs ys).1 u) (hi : Image b xs f m)
    (x : Fin n) :
    let z := probe A u b s.mem m x
    z.1 = (if x ∈ xs then some (f x).val else none) ∧
      z.2 ≤ guardFee A n + (if x ∈ xs then cell n b else 0) := by
  obtain ⟨he,_,hc⟩ := lookup_spec hp x
  have hm : (lookup A s.mem u x).1.1 = decide (x ∈ xs) :=
    he.trans (StoredStream.present N (Route.mask ys) xs x)
  by_cases hx : x ∈ xs
  · simp only [probe,hm,decide_eq_true hx,ite_true,read_spec hi hx,ite_eq_left hx]
    exact ⟨by trivial,Nat.add_le_add_right (Nat.add_le_add_right hc 1) _⟩
  · simp only [probe,hm,decide_eq_false hx,Bool.false_eq_true,ite_false,ite_eq_right hx,
      Nat.add_zero]
    exact ⟨by trivial,Nat.add_le_add_right hc 1⟩

def direct (I : Type) (A u b : ℕ) (d m : Bank) (x : Fin n) : List (Token I) × ℕ :=
  let z := probe A u b d m x
  (digits b (z.1.getD 0),z.2)

theorem direct_spec (I : Type) (hp : PanelAt A s (panel N xs ys).1 u)
    (hi : Image b xs f m) (hf : ∀ x ∉ xs, f x = 0) (x : Fin n) :
    let z := direct I A u b s.mem m x
    z.1 = tokens (StoredDigit.numeral b (f x).val) ∧
      z.2 ≤ guardFee A n + cell n b := by
  obtain ⟨he,hc⟩ := probe_spec hp hi x
  by_cases hx : x ∈ xs
  · rw [ite_eq_left hx] at he hc
    exact ⟨by simp only [direct,he,Option.getD_some,(digits_spec I b (f x).val).1],hc⟩
  · rw [ite_eq_right hx] at he hc
    refine ⟨?_,hc.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
    simp only [direct,he,(show (none : Option ℕ).getD 0 = 0 by rfl),hf x hx,ZMod.val_zero,
      (digits_spec I b 0).1]

end DyadicRank.StoredOperand
