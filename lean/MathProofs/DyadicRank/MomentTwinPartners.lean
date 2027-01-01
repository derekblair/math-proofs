import MathProofs.DyadicRank.MomentTwinPolarity

/-! Mark a vertex if one of its listed neighbors has the same
closed row. Only the already computed closed labels are compared.
Duplicates cost another comparison and leave the flag unchanged. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache.Slots (transfer)
open Finset
open Route (Input)
variable {n : ℕ}

def peerRate (h : ℕ) := h + transfer h h + h + 3

def peers (f : Fin n → Fin n) (x : Fin n) : List (Fin n) → Bool × ℕ
  | [] => (false,transfer (bits n) (bits n) + transfer (bits n) 1 + 1)
  | y :: ys =>
    let t := peers f x ys
    (decide (f x = f y) || t.1,t.2 + peerRate (bits n))

theorem peers_spec (f : Fin n → Fin n) (x : Fin n) (ys : List (Fin n)) :
    ((peers f x ys).1 = true ↔ ∃ y ∈ ys, f x = f y) ∧
    (peers f x ys).2 = transfer (bits n) (bits n) + transfer (bits n) 1 + 1 +
      ys.length * peerRate (bits n) := by
  induction ys with
  | nil => simp [peers]
  | cons y ys ih =>
    constructor
    · simp only [peers,Bool.or_eq_true,decide_eq_true_eq,ih.1,List.mem_cons]
      constructor
      · rintro (h | ⟨a,ha,he⟩)
        · exact ⟨y,Or.inl rfl,h⟩
        · exact ⟨a,Or.inr ha,he⟩
      · rintro ⟨a,rfl | ha,he⟩
        · exact Or.inl he
        · exact Or.inr ⟨a,ha,he⟩
    · simp only [peers,ih.2,List.length_cons,Nat.succ_mul,Nat.add_assoc]

def mark (N : Input n) (f : Fin n → Fin n) :=
  (fun x => (peers f x (N x)).1,∑ x, (peers f x (N x)).2)

def markPrice (n e h : ℕ) := n*(transfer h h + transfer h 1 + 1) + e*peerRate h

theorem mark_eq (N : Input n) (f : Fin n → Fin n) :
    (mark N f).2 = markPrice n (Arena.entries N) (bits n) := by
  have hc (x : Fin n) := (peers_spec f x (N x)).2
  simp only [mark,hc,markPrice,Arena.entries]
  rw [sum_add_distrib,← Finset.sum_mul,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

def mixed (N : Input n) := (mark N (candidate N true).1.left).1

theorem mixed_iff (N : Input n) (x : Fin n) :
    mixed N x = true ↔ ∃ y ∈ N x,
      (uniform N true x).toFinset = (uniform N true y).toFinset := by
  change (peers (canonical (uniform N true)).left x (N x)).1 = true ↔ _
  rw [(peers_spec _ _ _).1]
  simp only [canonical_left]

end DyadicRank.MomentTwin
