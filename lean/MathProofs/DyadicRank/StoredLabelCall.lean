import MathProofs.DyadicRank.StoredLabelSlice

/-! The directed call takes a source interval, a target interval
and a prepared host. The window preserves the host for later calls. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Pool (ptr)

def call (q n d ids idx i a raw src dir dst tmp out w : ℕ) (t : Shore) (b : Bank) : Pool.Result :=
  let u := slice ids idx w i a raw b
  let z := Pool.fromRaw q n d a raw src (ids+w*i) dir dst tmp out w t u.1
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1,u.2+z.2.2.2.2)

variable {n ids idx w i a raw src dir dst tmp out top q : ℕ} {N : Rows} {t : Shore}
  {b : Bank} [Fact q.Prime]

set_option maxHeartbeats 1400000 in
theorem call_spec (hi : Pool.Index N (List.range n) idx w (idx+w*n) b)
    (hp : Packed ids w b (List.range n)) (h : i+a ≤ n)
    (he : ids+w*n ≤ idx) (hd : idx+w*n ≤ raw)
    (hs : raw+w*(Emit.serial N (List.range' i a)).length ≤ src)
    (hc : Raw.limit src w a (volume N (List.range' i a)) ≤ dir)
    (hf : dir ≤ 2^w) (hw : 0 < w) (hn : dir+w*n ≤ dst)
    (ha : dst+w*a ≤ tmp) (hb : tmp+w*(Emit.serial N (List.range' i a)).length ≤ out)
    (hl : Pool.ceiling out w a (volume N (List.range' i a)) ≤ top) (hr : top ≤ b.size)
    (ht : t.2 ≤ n) (hq : q ≤ 2^w) (hk : t.2*a ≤ 2^w) (d : ℕ) :
    let xs := List.range' i a
    let M := Raw.compact N
    let ys := (merge M (pick q) t d xs).chosen
    let z := call q n d ids idx i a raw src dir dst tmp out w t b
    let A := panel (ZMod q) n N t xs
    let l := Project.frame M t xs ys out w
    let B : Matrix (Fin l.a) (Fin n) (ZMod q) := panel (ZMod q) n N t ys
    let c := z.2.2.2.1
    z.1 = ys.length ∧ z.1 = A.rank ∧ Packed dst w c ys ∧
      z.2.1 = (keys M t xs).length ∧ z.2.2.1 = (keys M t ys).length ∧
      Project.decode q xs.length l c * B = A ∧ Project.Matches l.base w l.m c B ∧
      Window raw top b c ∧ z.2.2.2.2 ≤ Pool.callPrice q w d N t xs := by
  have h₁ : src ≤ dir := (Nat.le_add_right ..).trans hc
  have h₂ : dir ≤ dst := (Nat.le_add_right ..).trans hn
  have h₃ : dst ≤ tmp := (Nat.le_add_right ..).trans ha
  have h₄ : tmp ≤ out := (Nat.le_add_right ..).trans hb
  have h₅ : out ≤ top := (Nat.le_add_right ..).trans hl
  have hs' := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  obtain ⟨hu,pu,px,cu⟩ := slice_spec hi hp h he hd (hs.trans (hs'.trans hr))
  have e : Pool.InputRows N (List.range' i a) raw src (ids+w*i) dir dst tmp out w top
      (slice ids idx w i a raw b).1 := by
    refine ⟨px,pu,?_,hs,by rwa [List.length_range'],?_,hw,hf,h₂,
      by rwa [List.length_range'],hb,by rwa [List.length_range'],hr.trans_eq hu.size.symm⟩
    · rw [List.length_range',Nat.add_assoc,← Nat.mul_add]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans
        (he.trans (((Nat.le_add_right ..).trans hd).trans ((Nat.le_add_right ..).trans hs)))
    · intro x hx
      rw [List.mem_range'_1] at hx
      exact (inside dir w (⟨x,by omega⟩ : Fin n)).trans hn
  have v := Pool.fromRaw_spec List.nodup_range' ht hq (by rwa [List.length_range']) e d
  rw (occs := .pos [1]) [List.length_range'] at v
  obtain ⟨hv,hv',py,hm,hk',hz,hm',hw',cv⟩ := v
  refine ⟨hv,hv',py,hm,hk',hz,hm',(hu.widen le_rfl (hs.trans hs')).trans
    (hw'.widen ((Nat.le_add_right ..).trans hs) le_rfl),?_⟩
  unfold Pool.callPrice
  rw [List.length_range']
  exact Nat.add_le_add cu cv

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
