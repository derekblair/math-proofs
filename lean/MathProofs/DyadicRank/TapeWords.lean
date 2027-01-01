import MathProofs.DyadicRank.ReverseStack
import MathProofs.DyadicRank.WordField

/-! Execute a tape on canonical residue words. Only constants are
pre-encoded. A frame saves the old operands of a multiplication,
including when a source and the destination have the same address. -/
namespace DyadicRank.Tape.Words
open Bits
variable {I : Type} {q b : ℕ}

def regs (x : I → ZMod q) := fun i => (x i).val

def frame : Frame I (ZMod q) → Frame I ℕ
  | .clear j => .clear j
  | .add j a c => .add j a c
  | .mul j a c x y => .mul j a c x.val y.val

def price (b : ℕ) := 2*(b+1) + productCost b

def gate (b q : ℕ) (x : I → ℕ) : Gate I → ℕ × ℕ
  | .const z => ((z : ZMod q).val,0)
  | .add a c => plus b q (x a) (x c)
  | .mul a c => times b q (x a) b (x c)

theorem gate_spec [NeZero q] (hq : q ≤ 2^b) (x : I → ZMod q) (g : Gate I) :
    (gate b q (regs x) g).1 = (eval g x).val ∧ (gate b q (regs x) g).2 ≤ price b := by
  cases g <;> simp only [gate,regs,plus_spec b hq,times_spec b hq,eval,price,productCost] <;>
    constructor <;> first | trivial | omega

theorem frame_save (x : I → ZMod q) (j : I) (g : Gate I) :
    save (regs x) j g = frame (save x j g) := by cases g <;> rfl

variable [DecidableEq I]

theorem write (x : I → ZMod q) (j : I) (v : ZMod q) :
    Function.update (regs x) j v.val = regs (Function.update x j v) := by
  funext i
  by_cases h : i = j <;> simp [regs,h]

def advance (b q : ℕ) : Code I → (I → ℕ) → List (Frame I ℕ) → List (Frame I ℕ) × ℕ
  | [], _, t => (t,0)
  | (j,g)::ps, x, t =>
    let v := gate b q x g
    let y := advance b q ps (Function.update x j v.1) (save x j g :: t)
    (y.1,y.2+v.2)

theorem advance_spec [NeZero q] (hq : q ≤ 2^b) (ps : Code I) (x : I → ZMod q)
    (t : List (Frame I (ZMod q))) :
    let y := advance b q ps (regs x) (t.map frame)
    y.1 = (forward ps x t).2.map frame ∧ y.2 ≤ ps.length*price b := by
  induction ps generalizing x t with
  | nil => simp [advance,forward]
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    have h := ih (Function.update x j (eval g x)) (save x j g :: t)
    obtain ⟨hv,hc⟩ := gate_spec hq x g
    simp only [advance,hv,write,frame_save,forward,List.length_cons,Nat.succ_mul]
    exact ⟨h.1,Nat.add_le_add h.2 hc⟩

def inc (b q : ℕ) (u : I → ℕ) (i : I) (z : ℕ) :=
  let v := plus b q (u i) z
  (Function.update u i v.1,v.2)

theorem inc_spec [NeZero q] (hq : q ≤ 2^b) (u : I → ZMod q) (i : I) (z : ZMod q) :
    inc b q (regs u) i z.val = (regs (bump u i z),2*(b+1)) := by
  unfold inc
  change (Function.update (regs u) i (plus b q (u i).val z.val).1,
    (plus b q (u i).val z.val).2) = _
  rw [plus_spec b hq]
  exact Prod.ext (write u i (u i+z)) rfl

def pop (b q : ℕ) (u : I → ℕ) : Frame I ℕ → (I → ℕ) × ℕ
  | .clear j => (Function.update u j 0,0)
  | .add j a c =>
    let v := inc b q (Function.update u j 0) a (u j)
    let w := inc b q v.1 c (u j)
    (w.1,v.2+w.2)
  | .mul j a c x y =>
    let r := times b q y b (u j)
    let s := times b q x b (u j)
    let v := inc b q (Function.update u j 0) a r.1
    let w := inc b q v.1 c s.1
    (w.1,r.2+s.2+v.2+w.2)

theorem pop_spec [NeZero q] (hq : q ≤ 2^b) (u : I → ZMod q) (e : Frame I (ZMod q)) :
    (pop b q (regs u) (frame e)).1 = regs (restore u e).1 ∧
      (pop b q (regs u) (frame e)).2 ≤ 2*price b := by
  have clear (j : I) : Function.update (regs u) j 0 = regs (Function.update u j 0) := by
    simpa only [ZMod.val_zero] using write u j 0
  have read (j : I) : regs u j = (u j).val := rfl
  cases e with
  | clear j => exact ⟨clear j,Nat.zero_le _⟩
  | add j a c =>
    simp only [frame,pop,clear,read,inc_spec hq,restore,price]
    exact ⟨trivial,by omega⟩
  | mul j a c x y =>
    simp only [frame,pop,clear,read,times_spec b hq,inc_spec hq,restore,price,productCost]
    exact ⟨trivial,by omega⟩

def rewind (b q : ℕ) : List (Frame I ℕ) → (I → ℕ) → (I → ℕ) × ℕ
  | [], u => (u,0)
  | e::t, u =>
    let v := pop b q u e
    let w := rewind b q t v.1
    (w.1,w.2+v.2)

theorem rewind_spec [NeZero q] (hq : q ≤ 2^b) (t : List (Frame I (ZMod q)))
    (u : I → ZMod q) (c : ℕ) :
    let y := rewind b q (t.map frame) (regs u)
    y.1 = regs (backward t (u,c)).1 ∧ y.2 ≤ t.length*(2*price b) := by
  induction t generalizing u c with
  | nil => simp [rewind,backward]
  | cons e t ih =>
    obtain ⟨hv,hc⟩ := pop_spec hq u e
    have h := ih (restore u e).1 (c+(restore u e).2)
    simp only [List.map_cons,rewind,hv,backward,List.length_cons]
    rw [Nat.succ_mul t.length (2*price b)]
    exact ⟨h.1,Nat.add_le_add h.2 hc⟩

end DyadicRank.Tape.Words
