import MathProofs.TomarPencil.Naming

/-! Decode the 54 objects of one table by using the checked numbering
of each packet's cells and slots. -/
namespace TomarPencil
open Finset Tiles ExactCover

def residue (p : ℕ) : Cell := ⟨p%9,Nat.mod_lt _ (by decide)⟩
def trit (n : ℕ) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def packetOf (p : ℕ) := trit (p/9)

namespace ExactCover.Tape
variable {D : Tape} {s : Six} {j : ℕ}

theorem Reads.cell (h : D.Reads j s) {p : ℕ} (k : p < 27) :
    D.digit j (p/9) = (s.cell (packetOf p)).val := by
  rcases (by omega : p/9 = 0 ∨ p/9 = 1 ∨ p/9 = 2) with e|e|e
  · rw [packetOf,e]; exact h.1
  · rw [packetOf,e]; exact h.2.1
  rw [packetOf,e]; exact h.2.2.1

theorem Reads.slot (h : D.Reads j s) {p : ℕ} (k : 27 ≤ p) (l : p < 54) :
    D.digit j (p/9) = (s.slot (packetOf p)).val := by
  rcases (by omega : p/9 = 3 ∨ p/9 = 4 ∨ p/9 = 5) with e|e|e
  · rw [packetOf,e]; exact h.2.2.2.1
  · rw [packetOf,e]; exact h.2.2.2.2.1
  rw [packetOf,e]; exact h.2.2.2.2.2

theorem Reads.objects_iff (h : D.Reads j s) (p : ℕ) :
    (D.objects j (fun k => 2^k)).testBit p = true ↔ p < 54 ∧ D.digit j (p/9) = p%9 := by
  simp only [objects,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  by_cases k : p < 27
  · rw [h.cell k]
    rcases (by omega : p/9 = 0 ∨ p/9 = 1 ∨ p/9 = 2) with e|e|e
    · rw [packetOf,e]
      change _ ↔ p < 54 ∧ s.x.val = p%9
      omega
    · rw [packetOf,e]
      change _ ↔ p < 54 ∧ s.y.val = p%9
      omega
    rw [packetOf,e]
    change _ ↔ p < 54 ∧ s.z.val = p%9
    omega
  by_cases l : p < 54
  · rw [h.slot (by omega) l]
    rcases (by omega : p/9 = 3 ∨ p/9 = 4 ∨ p/9 = 5) with e|e|e
    · rw [packetOf,e]
      change _ ↔ p < 54 ∧ s.u.val = p%9
      omega
    · rw [packetOf,e]
      change _ ↔ p < 54 ∧ s.v.val = p%9
      omega
    rw [packetOf,e]
    change _ ↔ p < 54 ∧ s.w.val = p%9
    omega
  omega

end ExactCover.Tape

namespace Board.Naming
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {G : Chart}
  (N : B.Naming G) {f : Fin 3 → Choice P L} {i : Fin 4} {s : Six} {D : Tape} {j : ℕ}

def number (i : Fin 4) (p : ℕ) : Object P L :=
  if p < 27 then Sum.inl (N.packet (packetOf p),N.cell (packetOf p) (residue p))
  else Sum.inr (N.packet (packetOf p),N.extra i (packetOf p) (residue p))

theorem object_in (g : G.good = true) (i p) : N.number i p ∈ B.objects (N.star i) := by
  unfold number
  split
  · exact (B.cell _).mpr ((N.lines _ _).mpr ⟨_,rfl⟩)
  exact (B.slot _).mpr ((N.slots g i _ _).mpr ⟨_,rfl⟩)

theorem code_iff (g : G.good = true) (d : N.Describes i f s)
    (h : D.Reads j s) {p} (hp : p < 54) :
    D.digit j (p/9) = p%9 ↔ N.number i p ∈ pack f := by
  unfold number
  split
  · rename_i k
    rw [pack_cell,d.first,(N.cell_inj _).eq_iff,h.cell k,← Fin.val_inj]
    exact eq_comm
  rw [pack_slot,d.second,(N.extra_inj g i _).eq_iff,h.slot (by omega) hp,← Fin.val_inj]
  exact eq_comm

end Board.Naming
end TomarPencil
