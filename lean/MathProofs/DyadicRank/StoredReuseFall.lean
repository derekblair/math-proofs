import MathProofs.DyadicRank.StoredReusePull

/-! Pop a literal or a binary operation. After the accumulations,
turn the link back towards its successor. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
open StoredUniform
variable {q w r : ℕ} {b : Bank} {p t : Code (ZMod q)} {u : Cmd (ZMod q)}
  {v g : ℕ → ZMod q}

def update (v g : ℕ → ZMod q) (j : ℕ) : Cmd (ZMod q) → ℕ → ZMod q
  | .leaf _ _ => g
  | .gate a => pull v g ⟨j,a.x,a.y,a.coeff⟩

def mulCost : Cmd (ZMod q) → ℕ
  | .leaf _ _ => 0
  | .gate a => StoredBit.weight a.coeff

def adjust (q w : ℕ) (b : Bank) (j : ℕ) (u : Cmd (ZMod q)) :=
  if left u = 0 then b else pullAt q w b j (left u) (right u) (param u)

theorem adjust_spec [NeZero q] (hq : q < 2^w) (h : legal ((u :: t) ++ p))
    (hs : spaced p (u :: t)) (hb : cursor (t ++ p)*w ≤ b.size)
    (ht : Trace w b p v g (u :: t)) :
    let c := adjust q w b (slot p t u) u
    c.size = b.size ∧ Trace w c p v (update v g (slot p t u) u) t ∧
      ∀ i, Off p i t → get w c i = get w b i := by
  cases u with
  | leaf => exact ⟨rfl,ht.1,fun _ _ => rfl⟩
  | gate a =>
    let j := slot p t (.gate a)
    have hx := (bounds h.2.1).1
    rw [adjust, left, ite_eq_right hx.ne']
    exact Trace.pullAt_spec ht.1 hs.1 hq hb ⟨j,a.x,a.y,a.coeff⟩ h.2.1 h.2.2 ht.2.2.2

theorem fall_eq [NeZero q] (h : legal ((u :: t) ++ p))
    (hd : Head w b (slot p t u) (last p t) u) (r x y : ℕ) :
    let j := slot p t u
    fall q w ⟨b,j,r,x,y⟩ =
      ⟨set w (adjust q w b j u) (j-4) r, last p t, j,
        x + 2 + 5*binary u + 2*mulCost u, y + 1 + 2*binary u⟩ := by
  simp only [fall, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  cases u with
  | leaf => rfl
  | gate a =>
    have hx := (bounds h.2.1).1
    have he : left (.gate a) ≠ 0 := hx.ne'
    simp only [adjust, ite_eq_right he, param, decode_tag, binary, mulCost]

theorem fall_spec [NeZero q] (hq : q < 2^w) (h : legal ((u :: t) ++ p))
    (hs : spaced p (u :: t)) (hb : cursor ((u :: t) ++ p)*w ≤ b.size)
    (ht : Trace w b p v g (u :: t)) (hr : r < 2^w) (x y : ℕ) :
    let j := slot p t u
    let s := fall q w ⟨b,j,r,x,y⟩
    s.next = last p t ∧ s.prev = j ∧ s.reads = x + 2 + 5*binary u + 2*mulCost u ∧
      s.writes = y + 1 + 2*binary u ∧ s.bank.size = b.size ∧
      Trace w s.bank p v (update v g j u) t ∧ Head w s.bank j r u ∧
      ∀ i, Off p i (u :: t) → get w s.bank i = get w b i := by
  have hl := hs.2
  rw [slot_end] at hb
  obtain ⟨ha,hv,ho⟩ := adjust_spec hq h hs
    ((Nat.mul_le_mul_right w (by omega)).trans hb) ht
  obtain ⟨hz,hp,he⟩ := set_spec (((Nat.mul_le_mul_right w
    (show slot p t u-4+1 ≤ slot p t u+2 by omega)).trans hb).trans_eq ha.symm) hr
  dsimp only
  rw [fall_eq h ht.2.1]
  refine ⟨rfl,rfl,rfl,rfl,hz.trans ha,?_,?_,fun i hi => (he i hi.2.1).trans (ho i hi.1)⟩
  · exact Trace.keep hv hs.1 (fun i hi => he i (by omega)) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact ht.2.1.turn hs.min hp fun i hi _ =>
      (he i hi.ne').trans (ho i (above hs.1 (by omega)))

end DyadicRank.StoredReuse.Machine
