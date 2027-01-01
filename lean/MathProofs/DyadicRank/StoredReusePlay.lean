import MathProofs.DyadicRank.StoredReuseReverse

/-! One invocation, including the output read and seed. No hypotheses
on payloads in descriptor slots or on nonzero input values. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
open StoredBit (products)
open StoredUniform
variable {q w k : ℕ} {b : Bank} {p t : Code (ZMod q)}

theorem play_spec [NeZero q] (hq : q < 2^w) (h : legal (t ++ p))
    (hs : spaced p t) (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (hp : records p = []) (hv : View w b (values p) (fun _ => 0) p)
    (hd : Ready w b p t 0) (hk : k ∈ live (t ++ p)) :
    let z := play q w t.length (entry p t 0) k b
    let s := z.2
    z.1 = values (t ++ p) k ∧ s.next = 0 ∧ s.prev = entry p t 0 ∧
      s.reads = 6*t.length + 7*(records t).length + 2*products (records t) + 1 ∧
      s.writes = 4*t.length + 2*(records t).length + 1 ∧ s.bank.size = b.size ∧
      View w s.bank (values (t ++ p))
        (sweep (values (t ++ p)) (records (t ++ p)) (seed k (ZMod q))) p ∧
      Ready w s.bank p t 0 ∧
      ∀ i, Off p i t → get w s.bank i = get w b i := by
  let a := forward q w t.length ⟨b,entry p t 0,0,0,0⟩
  obtain ⟨_,hp',hx,hy,ha,ht,ho⟩ := forward_spec hq h hs hc hb hv hd
  have hm := hb.trans_eq ha.symm
  obtain ⟨he,hz,he'⟩ := set_spec ((Nat.mul_le_mul_right w (bounds hk).2).trans hm)
    ((ZMod.val_lt (1 : ZMod q)).trans hq)
  have ht' := ht.change hs hk 1 hz he'
  have hu : Function.update (fun _ : ℕ => (0 : ZMod q)) k 1 = seed k (ZMod q) := by
    funext j
    by_cases hj : j = k <;> simp [seed, hj]
  rw [hu] at ht'
  obtain ⟨hn,hl,hx',hy',ha',hv',hd',ho'⟩ := reverse_spec hq h hs hc
    (hm.trans_eq he.symm) ht' (Nat.two_pow_pos w) hp (a.reads+1) (a.writes+1)
  simp only [play, hp', field, (ht.read hk).1, ZMod.natCast_zmod_val]
  refine ⟨trivial,hn,hl,hx'.trans ?_,hy'.trans ?_,ha'.trans (he.trans ha),hv',hd',fun i hi =>
    (ho' i hi).trans ((he' i (hi.adjoint hk)).trans (ho i hi))⟩
  · rw [show a.reads = _ from hx]; omega
  · rw [show a.writes = _ from hy]; omega

theorem input_leaf {i : ℕ} (hi : i ∈ leaves p) (t : Code (ZMod q)) : i ∈ leaves (t ++ p) := by
  induction t with
  | nil => exact hi
  | cons u t ih =>
    cases u with
    | leaf => exact Finset.mem_insert_of_mem ih
    | gate => exact ih

theorem pin_spec [NeZero q] (hq : q < 2^w) (h : legal (t ++ p))
    (hs : spaced p t) (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (hp : records p = []) (hv : View w b (values p) (fun _ => 0) p)
    (hd : Ready w b p t 0) (hk : k ∈ live (t ++ p)) {i : ℕ} (hi : i ∈ leaves p) :
    let a := (play q w t.length (entry p t 0) k b).2.bank
    field q w a i * field q w a (i+1) = mark i (t ++ p) k := by
  obtain ⟨_,_,_,_,_,_,ht,_,_⟩ := play_spec hq h hs hc hb hp hv hd hk
  obtain ⟨hx,hy⟩ := ht.read (leaves_live hi)
  simp only [field, hx, hy, ZMod.natCast_zmod_val]
  exact weighted h (input_leaf hi t) hk

end DyadicRank.StoredReuse.Machine
