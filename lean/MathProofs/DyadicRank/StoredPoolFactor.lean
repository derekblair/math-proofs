import MathProofs.DyadicRank.StoredPoolSource

/-! A directed modular factor call on the original compacted rows.
Only the source identifiers, rows and layout are supplied. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def factor (q n d a src names dir dst tmp out w : ℕ) (t : Shore) (b : Bank) :=
  let u := supply q d a src names dir dst tmp out w t b
  let z := Project.fromRows q n a u.count src tmp dst out w t u.bank
  (u.count,z.1,z.2.1,z.2.2.1,u.probes+z.2.2.2)

def price (q w d : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  let r := merge N (pick q) t d xs
  setup w d xs.length N r + Project.budget xs.length (keys N t xs).length (volume N xs)
    (volume N r.chosen) (Project.frame N t xs r.chosen 0 w)

abbrev Result := ℕ × ℕ × ℕ × Bank × ℕ

def Correct (q n : ℕ) [Fact q.Prime] (N : Rows) (t : Shore) (xs ys : List ℕ)
    (dst out w : ℕ) (z : Result) :=
  let A := panel (ZMod q) n N t xs
  let l := Project.frame N t xs ys out w
  let B : Matrix (Fin l.a) (Fin n) (ZMod q) := panel (ZMod q) n N t ys
  let c := z.2.2.2.1
  z.1 = ys.length ∧ z.1 = A.rank ∧ Packed dst w c ys ∧
    z.2.1 = (keys N t xs).length ∧ z.2.2.1 = (keys N t ys).length ∧
    Project.decode q xs.length l c * B = A ∧ Project.Matches l.base w l.m c B

variable {N : Rows} {t : Shore} {xs : List ℕ} {b : Bank}
  {q n src dir w names dst tmp out top : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1200000 in
theorem factor_spec (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n)
    (hq : q ≤ 2^w) (hw : t.2*xs.length ≤ 2^w)
    (h : Ready N xs src names dir dst tmp out w top b) (d : ℕ) :
    let ys := (merge N (pick q) t d xs).chosen
    let z := factor q n d xs.length src names dir dst tmp out w t b
    Correct q n N t xs ys dst out w z ∧ Window dir top b z.2.2.2.1 ∧
      z.2.2.2.2 ≤ price q w d N t xs := by
  obtain ⟨hu,ha,wu,cu⟩ := supply_spec hd hn ht hq hw h d
  have hy := (merge_rank (q := q) hd hn ht d).1
  have he := (peak_le (N := N) (out := out) (w := w) hd hy.distinct hy.subset t).trans h.space
  obtain ⟨hm,hk,hr,hc,hb,wz,cz⟩ := Project.fromRows_spec hd hn ht d hq hw ha
    (he.trans (h.room.trans_eq wu.size.symm))
  have hs : dir ≤ out := h.start.trans (((Nat.le_add_right ..).trans h.slots).trans
    ((Nat.le_add_right ..).trans h.buffer))
  simp only [factor,hu]
  exact ⟨⟨rfl,hr,ha.identifiers.keep wz (.inl ha.namesEnd),hm,hk,hc,hb⟩,
    wu.trans (wz.widen hs he),Nat.add_le_add cu cz⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
