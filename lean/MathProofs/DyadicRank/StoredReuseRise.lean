import MathProofs.DyadicRank.StoredReuseTrace

/-! Transfer a single ready header to the backward trace. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w r : ℕ} {b : Bank} {p t : Code (ZMod q)} {u : Cmd (ZMod q)}

def binary : Cmd (ZMod q) → ℕ
  | .leaf _ _ => 0
  | .gate _ => 1

theorem reads_eq (h : legal ((u :: t) ++ p)) :
    (if left u = 0 then 4 else 6 : ℕ) = 4 + 2*binary u := by
  cases u with
  | leaf => rfl
  | gate a =>
    have hx := (bounds h.2.1).1
    simp [left, hx.ne', binary]

theorem compute_eq [NeZero q] (h : legal ((u :: t) ++ p))
    (ht : Trace w b p (values (t ++ p)) (fun _ => 0) t) :
    compute q w b (left u) (right u) (param u) = eval u (values (t ++ p)) := by
  cases u with
  | leaf g z => simp [left, param, compute, eval]
  | gate a =>
    have hx := (bounds h.2.1).1
    simp only [compute, left, right, param, ite_eq_right hx.ne', decode_tag,
      field, (ht.read h.2.1).1, (ht.read h.2.2).1, ZMod.natCast_zmod_val,
      eval, StoredBit.Heap.result]
    cases a.coeff <;> rfl

def storeRise (w : ℕ) (b : Bank) (j prev value : ℕ) :=
  set w (set w (set w b (j-4) prev) j value) (j+1) 0

theorem storeRise_spec {j prev value : ℕ} (hj : 5 ≤ j)
    (hp : prev < 2^w) (hv : value < 2^w) (hb : (j+2)*w ≤ b.size) :
    let a := storeRise w b j prev value
    a.size = b.size ∧ get w a (j-4) = prev ∧ get w a j = value ∧ get w a (j+1) = 0 ∧
      ∀ i, i ≠ j-4 → i ≠ j → i ≠ j+1 → get w a i = get w b i := by
  obtain ⟨hs,hp',ho⟩ := set_spec ((Nat.mul_le_mul_right w
    (show j-4+1 ≤ j+2 by omega)).trans hb) hp
  obtain ⟨hs',hv',ho'⟩ := set_spec (((Nat.mul_le_mul_right w
    (show j+1 ≤ j+2 by omega)).trans hb).trans_eq hs.symm) hv
  obtain ⟨hs'',hz,ho''⟩ := set_spec (hb.trans_eq (hs'.trans hs).symm) (Nat.two_pow_pos w)
  exact ⟨hs''.trans (hs'.trans hs), (ho'' _ (by omega)).trans ((ho' _ (by omega)).trans hp'),
    (ho'' _ (by omega)).trans hv', hz,
    fun i h k l => (ho'' i l).trans ((ho' i k).trans (ho i h))⟩

theorem rise_spec [NeZero q] (hq : q < 2^w) (h : legal ((u :: t) ++ p))
    (hs : spaced p (u :: t)) (hc : cursor ((u :: t) ++ p) < 2^w)
    (hb : cursor ((u :: t) ++ p) * w ≤ b.size)
    (ht : Trace w b p (values (t ++ p)) (fun _ => 0) t)
    (hd : Head w b (slot p t u) r u) (x y : ℕ) :
    let s := rise q w ⟨b,slot p t u,last p t,x,y⟩
    s.next = r ∧ s.prev = slot p t u ∧ s.reads = x + (4 + 2*binary u) ∧
      s.writes = y + 3 ∧ s.bank.size = b.size ∧
      Trace w s.bank p (values ((u :: t) ++ p)) (fun _ => 0) (u :: t) ∧
      ∀ i, i ≠ slot p t u-4 → i ≠ slot p t u → i ≠ slot p t u+1 →
        get w s.bank i = get w b i := by
  have hl := hs.2
  have hm := last_lt p t
  rw [slot_end] at hc hb
  obtain ⟨ha,hp,hv,hz,ho⟩ := storeRise_spec hs.min
    (show last p t < 2^w by omega) ((ZMod.val_lt (eval u (values (t ++ p)))).trans hq) hb
  simp only [rise, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, compute_eq h ht, reads_eq h]
  refine ⟨trivial,trivial,trivial,trivial,ha,?_,ho⟩
  rw [Trace]
  refine ⟨Trace.keep ht hs.1 (fun j hj => ho j (by omega) (by omega) (by omega))
    (fun _ hj => old_value hj u) (fun _ _ => rfl),
    hd.turn hs.min hp (fun j hj hk => ho j (by omega) (by omega) (by omega)), ?_, ?_⟩
  · rw [List.cons_append, values, slot, Function.update_self]
    exact hv
  · rw [ZMod.val_zero]
    exact hz

end DyadicRank.StoredReuse.Machine
