import MathProofs.ATSPCore.GuardInput
import MathProofs.ATSPCore.Pivot

/-! Directed row reachability with a pinned jump, and connectivity
on active ports. Both evaluate on Boolean masks and equality tables. -/
noncomputable section
namespace ATSPCore.Guard
open Circuit Finset
open scoped Classical

def seedFee (n : ℕ) := n*(n*2+5)+1
def sightFee (n : ℕ) := floodFee n (seedFee n)
def joinFee (a : ℕ) := a*(a*(floodFee a 1+3)+5)+2

variable {V I : Type} [Fintype V] [Fintype I] {L : ℕ}
local notation "n" => Fintype.card V
local notation "a" => Fintype.card I

def seen (d : Guess V I L) (i : I) :=
  visible ⟨d.f.H,d.P.U⟩ d.f.r d.f.t d.B i

lemma seedBit (i : I) (v : V) : Has (G V I L) (seedFee n)
    (fun d => ∃ u ∈ d.f.H, d.f.r u = some i ∧ (d.f.t u = v ∨ (d.f.t u,v) ∈ d.B)) := by
  have jump (u : V) := dispatch_bit (G := G V I L) (fun d => d.f.t u)
    (fun z d => (z,v) ∈ d.B) (target u) (fun z => pin (z,v))
  have h := any _ (fun u => (fixed u).bin ((opt u (some i)).bin
    ((target u v).bin (jump u) Or) And) And)
  simpa only [seedFee,zero_add] using h

lemma sight (i : I) (v : V) : Has (G V I L) (sightFee n) (fun d => v ∈ seen d i) := by
  have h := reachBits (G := G V I L) (U := fun d => d.f.H)
    (p := fun d v => ∃ u ∈ d.f.H, d.f.r u = some i ∧ (d.f.t u = v ∨ (d.f.t u,v) ∈ d.B))
    (e := fun d u z => d.f.r u = none ∧ d.f.t u = z)
    (fun z => (fixed z).mono (by decide)) (seedBit i)
    (fun u z => (opt u none).bin (target u z) And)
  exact h.out (Set.singleton_subset_iff.mpr ⟨v,rfl⟩)

lemma port (i j : I) : Has (G V I L) (floodFee a 1)
    (fun d => j ∈ reach univ (fun k => i = k) (adjacent d.W)) := by
  have h := reachBits (G := G V I L) (U := fun _ => univ)
    (p := fun _ k => i = k) (t := 1) (e := fun d => adjacent d.W)
    (fun u => Has.lit _ _) (fun k => Has.lit _ _)
    (fun u v => (link (u,v)).bin (link (v,u)) Or)
  exact h.out (Set.singleton_subset_iff.mpr ⟨j,rfl⟩)

theorem connected : Has (G V I L) (joinFee a) (fun d => joins d.A d.W) := by
  have g := every _ fun i : I => (active (V := V) (L := L) i).bin
    (every _ fun j => (active (V := V) (L := L) j).bin (port i j) (fun p q => p → q)) (fun p q => p → q)
  simp only [zero_add] at g
  exact g

end ATSPCore.Guard
