import MathProofs.DyadicRank.StoredRetainedTree

/-! The combined footprint of a split is linear in its size and
the sum of the two ranks. The children share the same cap. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
variable {n q r i a d : ℕ} {vs : List (Fin n)} {G : Route.Input n}
  {f : Fin n → ℕ} {l t : Tree} {u v : Packet}

theorem combine_words {k : ℕ} (hk : k ≤ a)
    (hx : u.data.words = (k+(a-k))*u.data.rank)
    (hy : v.data.words = (a-k+k)*v.data.rank)
    (hu : u.data.rank ≤ r) (hv : v.data.rank ≤ r)
    (hl : l.words ≤ 2*d*k*r) (ht : t.words ≤ 2*d*(a-k)*r) :
    (Tree.fork u.data v.data l t).words ≤ 2*(d+1)*a*r := by
  rw [Tree.words,hx,hy,Nat.add_sub_of_le hk,Nat.sub_add_cancel hk]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a hu)
    (Nat.mul_le_mul_left a hv)) (Nat.add_le_add hl ht)).trans_eq ?_
  rw [← Nat.add_mul (2*d*k),← Nat.mul_add (2*d) k,Nat.add_sub_of_le hk]
  ring

theorem join (hs : Segment f vs i a)
    (hu : Checked q r G f i (a/2) (i+a/2) (a-a/2) u)
    (hv : Checked q r G f (i+a/2) (a-a/2) i (a/2) v)
    (hx : u.data.words = (a/2+(a-a/2))*u.data.rank)
    (hy : v.data.words = (a-a/2+a/2)*v.data.rank)
    (hl : Sound q r G f d i (a/2) (DyadicRank.left vs) l)
    (ht : Sound q r G f d (i+a/2) (a-a/2) (DyadicRank.right vs) t) :
    Sound q r G f (d+1) i a vs (.fork u.data v.data l t) := by
  obtain ⟨sl,sr⟩ := hs.split
  refine ⟨⟨hl.holds,ht.holds,?_,?_⟩,⟨?_,?_,hl.fits,ht.fits⟩,
    combine_words (Nat.div_le_self ..) hx hy hu.rank hv.rank hl.words ht.words⟩
  · exact fun x ha y hb => hu.holds x y (sl.bounds ha) (sr.bounds hb)
  · exact fun x ha y hb => hv.holds x y (sr.bounds ha) (sl.bounds hb)
  · exact (strip_length u.data q f i (i+a/2)).trans_le hu.rank
  · exact (strip_length v.data q f (i+a/2) i).trans_le hv.rank

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
