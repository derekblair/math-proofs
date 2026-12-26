import MathProofs.ATSPCore.Gather
import MathProofs.ATSPCore.Family
import MathProofs.ATSPCore.Budget

/-! Polynomial storage of padded input, interface program and one kit.
The exponent is independent of the dimensions and the original field widths. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

open Emit

def setupCost (n a b : ℕ) := readCap n a b + prep n a b

def capacity (n a b L m : ℕ) :=
  setupCost n a b + prepCode n a b + budget n a b L m

def Within (e : ℕ) := ∀ n a b L m N : ℕ, n ≤ N → a ≤ N → b ≤ N → L ≤ n → m ≤ n →
    capacity n a b L m ≤ (N+2)^e

open Meter.Poly in
lemma frontend_poly {s x y z : J → ℕ} (h : Poly s x) (i : Poly s y) (g : Poly s z) :
    Poly s (fun u => setupCost (x u) (y u) (z u) + prepCode (x u) (y u) (z u)) := by
  unfold setupCost readCap fillCap scanCap slots prepCode prep inletCount outletCount inputBits
  with_reducible repeat' first
      | assumption | apply c | apply net | apply add | apply mul

theorem polynomial : ∃ e, Within e := by
  have h : Poly Sizes.N Sizes.n := Poly.input Sizes.labels
  have g : Poly Sizes.N Sizes.a := Poly.input Sizes.ports
  have r : Poly Sizes.N Sizes.b := Poly.input Sizes.width
  obtain ⟨e,t⟩ := Meter.polynomial
  have work : Poly Sizes.N (fun x => budget x.n x.a x.b x.L x.m) :=
    ⟨e,fun x => t _ _ _ _ _ _ x.labels x.ports x.width x.depth x.outside⟩
  obtain ⟨u,le⟩ := (frontend_poly h g r).add work
  exact ⟨u,fun n a b L m N hn ha hb hL hm => le ⟨n,a,b,L,m,N,hn,ha,hb,hL,hm⟩⟩

theorem tape_code [Fintype V] [Fintype I] (L b : ℕ) :
    let n := Fintype.card V
    let a := Fintype.card I
    EncodableIn (Kit V I b L × Adapter V I b) (programSize n a b + prepCode n a b) :=
  program_size.pair adapter_size

end ATSPCore.Tape
