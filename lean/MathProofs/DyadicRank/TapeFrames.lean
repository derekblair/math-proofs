import MathProofs.DyadicRank.TapeRegisters
import MathProofs.DyadicRank.PrimeTape

/-! Finite frame storage. A valid prefix of the array represents a
stack in reverse address order. The suffix need not be initialized. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots
variable {I : Type} {b q : ℕ}

abbrev Store (I : Type) (b : ℕ) := Array (Frame I (Word b))

def trim (b : ℕ) : Frame I ℕ → Frame I (Word b)
  | .clear j => .clear j
  | .add j i k => .add j i k
  | .mul j i k x y => .mul j i k (narrow b x) (narrow b y)

def expand : Frame I (Word b) → Frame I ℕ
  | .clear j => .clear j
  | .add j i k => .add j i k
  | .mul j i k x y => .mul j i k x.val y.val

theorem expand_trim [NeZero q] (hq : q ≤ 2^b) (e : Frame I (ZMod q)) :
    expand (trim b (Words.frame e)) = Words.frame e := by
  cases e with
  | clear | add => rfl
  | mul j i k x y =>
    simp only [Words.frame,trim,expand,narrow_ok b _ (x.val_lt.trans_le hq),
      narrow_ok b _ (y.val_lt.trans_le hq)]

def Covers (m : Store I b) : List (Frame I (ZMod q)) → Prop
  | [] => True
  | e::t => m[t.length]? = some (trim b (Words.frame e)) ∧ Covers m t

variable {m : Store I b} {t : List (Frame I (ZMod q))}

theorem Covers.keep (h : Covers m t) (i : ℕ) (hi : t.length ≤ i)
    (v : Frame I (Word b)) : Covers (m.setIfInBounds i v) t := by
  induction t with
  | nil => trivial
  | cons e t ih =>
    rw [List.length_cons] at hi
    rw [Covers] at h ⊢
    refine ⟨?_,ih h.2 (by omega)⟩
    rw [Array.getElem?_setIfInBounds]
    split_ifs <;> first | exact h.1 | omega

theorem Covers.push (h : Covers m t) (hi : t.length < m.size) (e : Frame I (ZMod q)) :
    Covers (m.setIfInBounds t.length (trim b (Words.frame e))) (e::t) := by
  rw [Covers]
  exact ⟨by simp [Array.getElem?_setIfInBounds,hi],h.keep _ le_rfl _⟩

/-- Two tag bits, space for three finite addresses and two old words. -/
def frameBits (b a : ℕ) := 2+3*a+2*b
def framePort (b a L : ℕ) := transfer L (frameBits b a)
def upRate (b a L : ℕ) := Words.price b + (3*transfer a b + framePort b a L + L + 1)
def downRate (b a L : ℕ) := 2*Words.price b + (6*transfer a b + framePort b a L + L + 1)

variable [Fintype I]

/-- One pair of register reads serves both the product and its frame. -/
def execute (q : ℕ) (r : Array (Word b)) (j : I) : Gate I → (ℕ × ℕ) × Frame I (Word b)
  | .const z => (((z : ZMod q).val,0),.clear j)
  | .add i k => (Bits.plus b q (read r i) (read r k),.add j i k)
  | .mul i k =>
    let x := read r i
    let y := read r k
    (Bits.times b q x b y,.mul j i k (narrow b x) (narrow b y))

theorem execute_spec [NeZero q] {r : Array (Word b)} {x : I → ZMod q}
    (hr : Matches r x) (hq : q ≤ 2^b) (j : I) (g : Gate I) :
    let y := execute q r j g
    y.1.1 = (eval g x).val ∧ y.1.2 ≤ Words.price b ∧
      y.2 = trim b (Words.frame (save x j g)) := by
  have he : execute q r j g = (Words.gate b q (read r) g,trim b (save (read r) j g)) := by
    cases g <;> rfl
  have h := Words.gate_spec hq x g
  dsimp only
  rw [he,hr.2,Words.frame_save]
  exact ⟨h.1,h.2,rfl⟩

end DyadicRank.Tape.Ram
