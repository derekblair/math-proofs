import MathProofs.DyadicRank.StoredReuseFall

/-! The reverse traversal restores each successor. Returned adjoints
are unscaled, including those at a zero input. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
open StoredBit (products)
open StoredUniform
variable {q w r : ℕ} {b : Bank} {p t : Code (ZMod q)} {u : Cmd (ZMod q)}
  {v g : ℕ → ZMod q}

theorem products_cons :
    products (records (u :: t)) = mulCost u + products (records t) := by
  cases u with
  | leaf => rw [records, mulCost, zero_add]
  | gate => rfl

theorem sweep_cons :
    sweep v (records ((u :: t) ++ p)) g =
      sweep v (records (t ++ p)) (update v g (slot p t u) u) := by
  cases u <;> rfl

theorem reverse_spec [NeZero q] (hq : q < 2^w) (h : legal (t ++ p))
    (hs : spaced p t) (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (ht : Trace w b p v g t) (hr : r < 2^w) (hp : records p = []) (x y : ℕ) :
    let s := reverseRun q w t.length ⟨b,last p t,r,x,y⟩
    s.next = 0 ∧ s.prev = entry p t r ∧
      s.reads = x + 2*t.length + 5*(records t).length + 2*products (records t) ∧
      s.writes = y + t.length + 2*(records t).length ∧ s.bank.size = b.size ∧
      View w s.bank v (sweep v (records (t ++ p)) g) p ∧ Ready w s.bank p t r ∧
      ∀ i, Off p i t → get w s.bank i = get w b i := by
  induction t generalizing r b g x y with
  | nil =>
    simp only [List.nil_append, hp, sweep]
    exact ⟨rfl,rfl,rfl,rfl,rfl,ht,trivial,fun _ _ => rfl⟩
  | cons u t ih =>
    have hl := hs.2
    let j := slot p t u
    let z := fall q w ⟨b,j,r,x,y⟩
    obtain ⟨hn,hp',hx,hy,ha,hv,hd,ho⟩ := fall_spec hq h hs hb ht hr x y
    have hz : z = ⟨z.bank,last p t,j,z.reads,z.writes⟩ :=
      by rw [← show z.next = last p t from hn, ← show z.prev = j from hp']
    rw [slot_end] at hc hb
    have hj : slot p t u < 2^w := by omega
    have hz' : reverseRun q w (u :: t).length ⟨b,last p (u :: t),r,x,y⟩ =
        reverseRun q w t.length ⟨z.bank,last p t,j,z.reads,z.writes⟩ :=
      congrArg (reverseRun q w t.length) hz
    obtain ⟨hn',hp'',hx',hy',ha',hv',hd',ho'⟩ := ih (legal_tail h) hs.1 (by omega)
      (((Nat.mul_le_mul_right w (by omega)).trans hb).trans_eq ha.symm) hv hj z.reads z.writes
    rw [hz', sweep_cons]
    refine ⟨hn',hp'',hx'.trans ?_,hy'.trans ?_,ha'.trans ha,hv',⟨hd',?_⟩,fun i hi =>
      (ho' i hi.1).trans (ho i hi)⟩
    · rw [show z.reads = _ from hx, gates, products_cons, List.length_cons]
      omega
    · rw [show z.writes = _ from hy, gates, List.length_cons]
      omega
    · exact hd.keep hs.min fun i hi _ => ho' i (above hs.1 (by omega))

end DyadicRank.StoredReuse.Machine
