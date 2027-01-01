import MathProofs.DyadicRank.StoredPoolJoin

/-! Child calls share the row buffer and selector workspace. The
second source cursor moves by half the input length, but the second
destination cursor moves by the number returned by the first call. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

def descend (q : ℕ) (t : Shore) (dir tmp out w : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bank → Emit.Sent
  | 0, a, names, dst, b => node q t a dir names dst tmp out w b
  | d+1, a, names, dst, b =>
    if a < 2 then node q t a dir names dst tmp out w b else
      let k := a/2
      let u := descend q t dir tmp out w d k names dst b
      let v := descend q t dir tmp out w d (a-k) (names+w*k) (dst+w*u.count) u.bank
      branch q t dir dst tmp out w u v

variable {N : Rows} {t : Shore} {xs : List ℕ} {b : Bank}
  {q n dir w cut names dst tmp out top : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1600000 in
theorem descend_spec (hd : xs.Nodup) (hn : simple N xs) (hcol : t.2 ≤ n) (hq : q ≤ 2^w)
    (hw : t.2*xs.length ≤ 2^w) (hi : Index N xs dir w cut b)
    (hp : Packed names w b xs) (he : names+w*xs.length ≤ cut)
    (hl : cut ≤ dst) (hs : dst+w*xs.length ≤ tmp)
    (hr : Room N t xs tmp out w top) (ht : top ≤ b.size) (d : ℕ) :
    SentRun w d dst top b (merge N (pick q) t d xs)
      (descend q t dir tmp out w d xs.length names dst b) := by
  induction d generalizing xs names dst b with
  | zero => exact leaf_spec hd hn hq hw hi hp (by omega) hl hs hr ht 0
  | succ d ih =>
    rw [descend,merge]
    split
    · exact leaf_spec hd hn hq hw hi hp (by omega) hl hs hr ht (d+1)
    · have sl : left xs ⊆ xs := List.take_subset _ _
      have sr : right xs ⊆ xs := List.drop_subset _ _
      have hd' : (left xs ++ right xs).Nodup := by rwa [halves]
      obtain ⟨ha,hb,_⟩ := List.nodup_append'.mp hd'
      have na : simple N (left xs) := fun x h => hn x (sl h)
      have nb : simple N (right xs) := fun x h => hn x (sr h)
      have a := (merge_rank (q := q) ha na hcol d).1
      have c := (merge_rank (q := q) hb nb hcol d).1
      have ea : (left xs).length = xs.length/2 := by simp [left,Nat.div_le_self]
      have eb : (right xs).length = xs.length-xs.length/2 := List.length_drop
      have ep : w*xs.length = w*(left xs).length+w*(right xs).length := by
        rw [← Nat.mul_add,← List.length_append,halves]
      obtain ⟨pa,pb⟩ := Emit.packed_append.mp
        (show Packed names w b (left xs ++ right xs) by rwa [halves])
      rw [ep] at he hs
      have hu := ih ha na ((Nat.mul_le_mul_left _ (ha.length_le_of_subset sl)).trans hw)
        (hi.restrict sl) pa (by omega) hl (by omega) (hr.restrict hd ha sl) ht
      have hy := pb.keep hu.window (.inl (by omega))
      have hx := Nat.mul_le_mul_left w (a.distinct.length_le_of_subset a.subset)
      have hv := ih hb nb ((Nat.mul_le_mul_left _ (hb.length_le_of_subset sr)).trans hw)
        ((hi.keep hu.window hl).restrict sr) hy (by omega)
        (hl.trans (Nat.le_add_right dst (w*(merge N (pick q) t d (left xs)).chosen.length)))
        (by omega) (hr.restrict hd hb sr) (ht.trans_eq hu.window.size.symm)
      have z := branch_spec (tmp := tmp) (out := out) hd' (by rwa [halves]) hq (by rwa [halves]) (by rwa [halves])
        hl (by rw [List.length_append,Nat.mul_add]; exact hs) (by rwa [halves]) ht a c hu hv
      dsimp only
      rw [← ea,show xs.length-(left xs).length = (right xs).length by omega,hu.count]
      exact z

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
