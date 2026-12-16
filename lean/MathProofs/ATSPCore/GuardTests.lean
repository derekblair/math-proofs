import MathProofs.ATSPCore.GuardReach
import MathProofs.ATSPCore.Schedule

/-! Two guard bits, including rejection, for every generated setting.
The tree bit does not depend on which setting was supplied. -/
noncomputable section
namespace ATSPCore.Guard
open Circuit Finset
open scoped Classical

def pinFee (n : ℕ) := n*n*10+2
def treeFee (n a : ℕ) := joinFee a + pinFee n + 1
def paidFee (n a : ℕ) := a*(n*2+4)+2
def forcedFee (n a : ℕ) := a*a*(n*(sightFee n+2)+4)+2
def linkFee (n a : ℕ) := (n*3+2)+(paidFee n a+forcedFee n a+1)+1
def guardFee (n a : ℕ) := treeFee n a + linkFee n a + 2

variable {V I : Type} [Fintype V] [Fintype I] {L : ℕ}
local notation "n" => Fintype.card V
local notation "a" => Fintype.card I

theorem tree : Has (G V I L) (treeFee n a) (fun d => Stream.treeTest d.P d.A d.W d.B) := by
  have proper : Has (G V I L) (pinFee n) (fun d => Proper d.P d.B) := by
    have h := every _ fun e : V × V => (pin (I := I) (L := L) e).bin
      (((col e.1).bin (row e.1).neg And).bin ((row e.2).bin (col e.2).neg And) And)
      (fun p q => p → q)
    rw [Fintype.card_prod] at h
    apply (h.mono (show _ ≤ pinFee n by unfold pinFee; omega)).convert
    simp [Proper,Parts.exits,Parts.sinks]
  apply (connected.bin proper And).convert
  intro d
  simp [Stream.treeTest,small_size d.links,small_size d.pins]

lemma paid : Has (G V I L) (paidFee n a) (fun d => ∀ i ∈ d.A, ∃ u ∈ d.f.H, d.f.r u = some i) := by
  have h := every _ fun i => (active (V := V) (I := I) (L := L) i).bin
    (any _ fun u => (fixed u).bin (opt u (some i)) And) (fun p q => p → q)
  simp only [zero_add] at h
  exact h

lemma forced : Has (G V I L) (forcedFee n a)
    (fun d => ∀ e ∈ d.W, ∃ v ∈ seen d e.1, d.f.r v = some e.2) := by
  have h := every _ fun e : I × I => (link (V := V) (L := L) e).bin
    (any _ fun v => (sight e.1 v).bin (opt v (some e.2)) And) (fun p q => p → q)
  simp only [Fintype.card_prod,add_zero,zero_add] at h
  exact h

theorem links : Has (G V I L) (linkFee n a)
    (fun d => Stream.linkTest d.P d.A d.W d.B L d.f) := by
  have sub := every _ fun v : V => (fixed (I := I) (L := L) v).bin (row v) (fun p q => p → q)
  apply (sub.bin (paid.bin forced And) And).convert
  intro d
  simp only [Stream.linkTest,setting_size d.rows,true_and,seen]
  rfl

theorem guard_resources (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :
    ∃ c : Net (Port V I) Bool, ∀ d : Guess V I L,
      let r := fire c (input d)
      (r.value false = true ↔ Stream.treeTest d.P d.A d.W d.B) ∧
      (r.value true = true ↔ Stream.linkTest d.P d.A d.W d.B L d.f) ∧
      r.ticks ≤ guardFee (Fintype.card V) (Fintype.card I) ∧
      r.peak ≤ guardFee (Fintype.card V) (Fintype.card I) := by
  let f := fun d : Guess V I L => fun i : Bool =>
    if i then Stream.linkTest d.P d.A d.W d.B L d.f else Stream.treeTest d.P d.A d.W d.B
  have h := Makes.pair (tree (V := V) (I := I) (L := L)) links
  obtain ⟨c,le,e⟩ := compile input f (h.out (by
    rintro _ ⟨i,rfl⟩
    cases i
    · exact .inl rfl
    exact .inr rfl))
  refine ⟨c,fun d => ?_⟩
  dsimp only
  rw [fire_exact,Fintype.card_bool]
  exact ⟨e d false,e d true,Nat.add_le_add_right le _,Nat.add_le_add_right le _⟩

end ATSPCore.Guard
