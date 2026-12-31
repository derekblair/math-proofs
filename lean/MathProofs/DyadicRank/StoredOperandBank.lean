import MathProofs.DyadicRank.StoredOperandBudget
import MathProofs.DyadicRank.StoredBuildBankSize

/-! Match each retained coordinate by its two producers. Charge
the full row width even for a plain digit or an absent coordinate.
An inherited producer retains its original root and bank. -/
noncomputable section
namespace DyadicRank.StoredOperand
open StoredBuild (Col Row pick part bank Place Cells vertex pack toll)
open StoredLayer (tokens)
open StoredCoeff (Packet)
open Tape (Formula)
variable {I : Type} {n j R : ℕ} {c : Fin n → ℕ}

abbrev SourceRow (n : ℕ) (I : Type) := Fin n → Packet I
abbrev SourcePair (n : ℕ) (I : Type) := SourceRow n I × SourceRow n I

def Paid (c : Fin n → ℕ) (f : Row n I) (g : SourceRow n I) :=
  ∀ x, (g x).1 = tokens (f x) ∧ (g x).2 ≤ c x

def Match (c : Fin n → ℕ) (f : Row n I × Row n I) (g : SourcePair n I) :=
  Paid c f.1 g.1 ∧ Paid c f.2 g.2

open StoredBuild (prepare width)
open StoredPath (Heap PanelAt)
open StoredStream (clean)
open Route (Input panel)
open Sieve.Pinned (middleInputs)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
section
variable {q A H b u p : ℕ} {v : Heap} {N : Input n} {a h m : Bank}
variable {xs ys : List (Fin n)} {f : Fin n → ZMod q}

def price (N : Input n) (A H b : ℕ) (x : Fin n) :=
  width (prepare N).1 x * unit A H n b

theorem paid_direct (I : Type) (H : ℕ) (hp : PanelAt A v (panel (clean N) xs ys).1 u)
    (hi : Image b xs f m) (hf : ∀ x ∉ xs, f x = 0) :
    Paid (price N A H b) (fun x => StoredDigit.numeral b (f x).val)
      (direct I A u b v.mem m) := by
  intro x
  obtain ⟨he,hc⟩ := direct_spec I hp hi hf x
  have ht : guardFee A n+cell n b ≤ unit A H n b := by unfold unit rate; omega
  unfold price
  exact ⟨he,(hc.trans ht).trans (Nat.le_mul_of_pos_left _
    (show 0 < width (prepare N).1 x by unfold width; omega))⟩

theorem paid_outgoing (hp : PanelAt A v (panel (clean N) xs ys).1 u)
    (hi : Image b xs f m) (hl : Indexed H (prepare N).1.rows a h) (i : Fin p) :
    Paid (price N A H b) (fun x => StoredBuild.project (StoredCut.outSet N x ∩ xs.toFinset)
      (middleInputs n p i) (fun j => StoredDigit.numeral b (f j).val))
      (indexed A u b H v.mem m a h i) := by
  intro x
  obtain ⟨he,hc⟩ := outgoing hp hi hl i x
  unfold price
  refine ⟨he,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  unfold width
  omega

theorem paid_incoming (hp : PanelAt A v (panel (clean N) ys xs).1 u)
    (hi : Image b ys f m) (hl : Indexed H (prepare N).1.cols a h) (i : Fin p) :
    Paid (price N A H b) (fun x => StoredBuild.project (StoredCut.inSet N x ∩ ys.toFinset)
      (middleInputs n p i) (fun j => StoredDigit.numeral b (f j).val))
      (indexed A u b H v.mem m a h i) := by
  intro x
  obtain ⟨he,hc⟩ := incoming hp hi hl i x
  unfold price
  refine ⟨he,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  unfold width
  omega

end

def choose : List (SourcePair n I) → ℕ → SourcePair n I
  | [], _ => (fun _ => ([.lit 0],0),fun _ => ([.lit 0],0))
  | a :: _, 0 => a
  | _ :: w, k+1 => choose w k

theorem choose_spec {a : Col n I} {g : List (SourcePair n I)}
    (h : List.Forall₂ (Match c) a g) (k : ℕ) :
    Match c (pick a k) (choose g k) := by
  induction h generalizing k with
  | nil => exact ⟨fun _ => ⟨rfl,Nat.zero_le _⟩,fun _ => ⟨rfl,Nat.zero_le _⟩⟩
  | cons h _ ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih k

def request (s t : Finset (Fin n)) (g : List (SourcePair n I)) (k : ℕ) :
    Bool → Place s t → Packet I
  | false, .inl x => (choose g k).1 (vertex s x)
  | true, .inr y => (choose g k).2 (vertex t y)
  | _, _ => ([.lit 0],0)

theorem request_spec (s t : Finset (Fin n)) {a : Col n I} {g : List (SourcePair n I)}
    (h : List.Forall₂ (Match c) a g) (k : ℕ) (b : Bool) (v : Place s t) :
    let z := request s t g k b v
    z.1 = tokens (part s t a k b v) ∧ z.2 ≤ toll s t c v := by
  cases b <;> cases v
  · exact (choose_spec h k).1 _
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact (choose_spec h k).2 _

def fetch (s t : Finset (Fin n)) (R : ℕ) (g : Fin j → List (SourcePair n I))
    (u : Cells s t j R) :=
  let z := (pack s t j R).symm u.2
  request s t (g z.2.1) z.2.2.val u.1 z.1

variable {s t : Finset (Fin n)} {a : Fin j → Col n I} {g : Fin j → List (SourcePair n I)}

theorem fetch_eq (h : ∀ i, List.Forall₂ (Match c) (a i) (g i)) (u : Cells s t j R) :
    (fetch s t R g u).1 = tokens (bank s t R a u) :=
  (request_spec s t (h ((pack s t j R).symm u.2).2.1)
    ((pack s t j R).symm u.2).2.2.val u.1 ((pack s t j R).symm u.2).1).1

open Finset

theorem side_le (h : ∀ i, List.Forall₂ (Match c) (a i) (g i)) (b : Bool) :
    (∑ z, (fetch s t R g (b,z)).2) ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(j*R) := by
  rw [← Equiv.sum_comp (pack s t j R),Fintype.sum_prod_type]
  have ht : (∑ u, toll s t c u) = (∑ x ∈ s, c x)+(∑ y ∈ t, c y) := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (StoredBuild.vertex_sum s c) (StoredBuild.vertex_sum t c)
  rw [← ht,sum_mul]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ _z : Fin j × Fin R, toll s t c u := by
      refine sum_le_sum fun z _ => ?_
      simp only [fetch,Equiv.symm_apply_apply]
      exact (request_spec s t (h z.1) z.2.val b u).2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.nsmul_eq_mul,mul_comm]

end DyadicRank.StoredOperand
