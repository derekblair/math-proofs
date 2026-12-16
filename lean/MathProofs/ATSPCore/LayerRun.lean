import MathProofs.ATSPCore.VisitCuts

/-! Reject impossible layer sizes before visiting any masks. A common
bound on the integer branch factor covers every valid layer. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def layerCap (n a b L k : ℕ) :=
  ledger n a L + (outWidth n b+2+visitCap n a b L k)

def Leads (p m L w : ℕ) :=
  ∀ d s, d ≤ m → d+s ≤ (L+1)*m → leading p m d s ≤ w

lemma Leads.pos {L : ℕ} (h : Leads p m L w) : 1 ≤ w := by
  have z := h 0 0 (by omega) (by simp)
  simp only [leading,add_zero,Nat.choose_zero_right,one_mul] at z
  exact (Nat.one_le_pow _ _ (by decide)).trans z

lemma max_leading (p m L : ℕ) :
    ∃ w, Leads p m L w ∧ ∀ B : ℚ,
      (∀ d s, d ≤ m → d+s ≤ (L+1)*m → branch p m d s ≤ B) → w ≤ B := by
  let h := (L+1)*m
  let S := (range (m+1) ×ˢ range (h+1)).filter (fun e => e.1+e.2 ≤ h)
  have mem (d s : ℕ) : (d,s) ∈ S ↔ d ≤ m ∧ d+s ≤ h := by
    simp only [S,mem_filter,mem_product,mem_range]
    omega
  obtain ⟨⟨d,s⟩,g,le⟩ := exists_max_image S (fun e => leading p m e.1 e.2)
    ⟨(0,0),(mem ..).mpr (by simp)⟩
  refine ⟨leading p m d s,fun i j a b => le (i,j) ((mem ..).mpr ⟨a,b⟩),?_⟩
  intro B bound
  rw [leading_eq]
  exact bound d s ((mem ..).mp g).1 ((mem ..).mp g).2

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (dta : Packet V I b) (S : Finset V) (d s : ℕ)

def layer (k : ℕ) :=
  Run.pre (ledger N₀ A₀ L) (ledger N₀ A₀ L)
    (if 2*d+s ≤ S.card then visit c dta S d s k else literal (outWidth N₀ b) none)

variable {S d s}
theorem layer_ok (h : Leads S.card (univ \ S).card L w)
    (hd : d ≤ (univ \ S).card) (hs : d+s ≤ (L+1)*(univ \ S).card) :
    let k := levels S L
    FitsRun (layer c j S d s k) (Stream.visit S d s fun P => Stream.price j.N S P L k)
      (w*loadFactor N₀ A₀ L k) (layerCap N₀ A₀ b L k) := by
  have hw := positive_mul h.pos (load_pos N₀ A₀ L (levels S L))
  dsimp only [layer,layerCap]
  apply FitsRun.pay _ hw
  split
  next valid =>
    exact (visit_ok c j hd hs valid).lift (Nat.mul_le_mul_right _ (h d s hd hs))
      (Nat.le_add_left ..)
  next bad =>
    rw [skipped j.N hd hs bad]
    exact miss _ hw (Nat.le_add_right ..)

end ATSPCore.Meter
