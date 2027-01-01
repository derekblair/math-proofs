import MathProofs.DyadicRank.StoredPoolStages

/-! The right return begins at the actual end of the left return.
Its write window protects the live prefix, even when either rank is zero. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def branch (q : ℕ) (t : Shore) (dir dst tmp out w : ℕ) (u v : Emit.Sent) :=
  Emit.extra (u.probes+v.probes) (node q t (u.count+v.count) dir dst dst tmp out w v.bank)

def SentRun (w d dst top : ℕ) (b : Bank) (r : Run) (z : Emit.Sent) :=
  Delivered dst w top b r.chosen (layers w (d+1) r.level) z

variable {N : Rows} {t : Shore} {xs ys : List ℕ} {b : Bank} {u v : Emit.Sent}
  {q n dir w cut names dst tmp out top d : ℕ} [Fact q.Prime] {l r : Run}

theorem leaf_spec (hd : xs.Nodup) (hn : simple N xs) (hq : q ≤ 2^w)
    (hw : t.2*xs.length ≤ 2^w) (hi : Index N xs dir w cut b)
    (hp : Packed names w b xs) (he : names+w*xs.length ≤ tmp)
    (hl : cut ≤ dst) (hs : dst+w*xs.length ≤ tmp)
    (hr : Room N t xs tmp out w top) (ht : top ≤ b.size) (d : ℕ) :
    SentRun w d dst top b (leaf N (pick q) t xs) (node q t xs.length dir names dst tmp out w b) := by
  have h := node_spec hd hn hq hw hi hp he hl hs hr ht
  refine ⟨h.count,h.packed,h.window,?_⟩
  rw [layers]
  exact h.probes.trans (Nat.le_add_right ..)

theorem combined_basis (hd : (xs ++ ys).Nodup) (ha : Basis (ZMod q) n N t xs l.chosen)
    (hb : Basis (ZMod q) n N t ys r.chosen) :
    (l.chosen ++ r.chosen).Nodup ∧ l.chosen ++ r.chosen ⊆ xs ++ ys := by
  have h := (List.nodup_append'.mp hd).2.2
  refine ⟨List.nodup_append'.mpr ⟨ha.distinct,hb.distinct,
    fun _ hx hy => h (ha.subset hx) (hb.subset hy)⟩,?_⟩
  intro x hx
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun he => ha.subset he)
    (fun he => hb.subset he))

set_option maxHeartbeats 900000 in
theorem branch_spec (hd : (xs ++ ys).Nodup) (hn : simple N (xs ++ ys)) (hq : q ≤ 2^w)
    (hw : t.2*(xs ++ ys).length ≤ 2^w) (hi : Index N (xs ++ ys) dir w cut b)
    (hl : cut ≤ dst) (hs : dst+w*(xs ++ ys).length ≤ tmp)
    (hr : Room N t (xs ++ ys) tmp out w top) (ht : top ≤ b.size)
    (ha : Basis (ZMod q) n N t xs l.chosen) (hb : Basis (ZMod q) n N t ys r.chosen)
    (hu : SentRun w d dst top b l u)
    (hv : SentRun w d (dst+w*l.chosen.length) top u.bank r v) :
    SentRun w (d+1) dst top b (combine N (pick q) t l r)
      (branch q t dir dst tmp out w u v) := by
  obtain ⟨hd',hsub⟩ := combined_basis hd ha hb
  have hlen := hd'.length_le_of_subset hsub
  have hp := Emit.packed_append.mpr ⟨hu.packed.keep hv.window (.inl le_rfl),hv.packed⟩
  have e := hu.window.trans (hv.window.widen (Nat.le_add_right ..) le_rfl)
  have hs' := (Nat.add_le_add_left (Nat.mul_le_mul_left w hlen) dst).trans hs
  have z := node_spec hd' (fun x hx => hn x (hsub hx)) hq ((Nat.mul_le_mul_left _ hlen).trans hw)
    ((hi.keep e hl).restrict hsub) hp hs' hl hs' (hr.restrict hd hd' hsub) (ht.trans_eq e.size.symm)
  rw [branch,hu.count,hv.count,← List.length_append]
  refine ⟨z.count,z.packed,e.trans z.window,?_⟩
  rw [layers]
  change u.probes + v.probes + _ ≤ _ + layers w (d+1) (fun j => join (l.level j) (r.level j))
  rw [layers_join,Nat.add_comm (u.probes+v.probes)]
  exact Nat.add_le_add z.probes (Nat.add_le_add hu.probes hv.probes)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
