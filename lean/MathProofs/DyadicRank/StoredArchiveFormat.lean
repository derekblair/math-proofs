import MathProofs.DyadicRank.StoredArchivePacket

/-! Read the two counts to locate both factors and the next packet.
The two matrix dimensions use the source length and returned rank. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)
open Lookup (Packed)

structure Job where
  first : ℕ
  size : ℕ
  target : Shore

def Job.rows (j : Job) := List.range' j.first j.size

def Job.allow (j : Job) (r : ℕ) (N : Rows) :=
  2+volume N j.rows+r*j.size

def Job.price (j : Job) (q w h : ℕ) (N : Rows) :=
  Pool.callPrice q w h N j.target j.rows

structure Header where
  rank : ℕ
  hits : ℕ
  keysAt : ℕ
  leftAt : ℕ
  next : ℕ
  probes : ℕ

def header (s w x : ℕ) (b : Bank) : Header :=
  let d := fetch w s b
  let k := fetch w (s+w) b
  let p := s+w+w
  let t := p+w*k.1.val
  ⟨d.1.val,k.1.val,p,t,t+w*(d.1.val*x),d.2+k.2⟩

def Valid (q n w : ℕ) [Fact q.Prime] (N : Rows) (j : Job) (xs : List ℕ) :=
  ∀ s b, Packed s w b xs →
    let u := header s w j.size b
    let A := panel (ZMod q) n N j.target j.rows
    u.rank = A.rank ∧ u.next = s+w*xs.length ∧ u.probes = 2*w ∧
      ∃ B : Matrix (Fin u.rank) (Fin n) (ZMod q),
        Project.Matches u.keysAt w u.hits b B ∧ matrix q j.rows.length u.rank u.leftAt w b * B = A

variable {q n : ℕ} [Fact q.Prime] {N : Rows} {j : Job} {l : Frame} {b : Bank}
  {B : Matrix (Fin l.a) (Fin n) (ZMod q)}

theorem valid (ha : l.a = (panel (ZMod q) n N j.target j.rows).rank)
    (hb : Project.Matches l.base l.w l.m b B)
    (hc : Project.decode q j.rows.length l b * B = panel (ZMod q) n N j.target j.rows) :
    Valid q n l.w N j (packet j.size l b) := by
  intro s c hp
  obtain ⟨hd,ht⟩ := Emit.packed_cons.mp hp
  obtain ⟨hk,hu⟩ := Emit.packed_cons.mp ht
  change Packed (s+l.w+l.w) l.w c (words l.base l.w l.m b ++ words (limit l) l.w (l.a*j.size) b) at hu
  obtain ⟨hy,hz⟩ := Emit.packed_append.mp hu
  rw [length] at hz
  have hj : j.rows.length = j.size := List.length_range'
  have hm := matrix_copy hz q
  have hm' : matrix q j.rows.length l.a (s+l.w+l.w+l.w*l.m) l.w c =
      Project.decode q j.rows.length l b := by rw [hj]; exact hm
  have hh : header s l.w j.size c =
      ⟨l.a,l.m,s+l.w+l.w,s+l.w+l.w+l.w*l.m,
        s+l.w+l.w+l.w*l.m+l.w*(l.a*j.size),l.w+l.w⟩ := by
    simp only [header,hd,hk,fetch_probes]
  dsimp only
  rw [hh,packet_length]
  dsimp only
  refine ⟨ha,by ring,by ring,B,matches_copy hy hb,?_⟩
  rw [hm',hc]

inductive Tape (q n w : ℕ) [Fact q.Prime] (N : Rows) : List Job → List ℕ → Prop
  | nil : Tape q n w N [] []
  | cons {j js xs ys} : Valid q n w N j xs → Tape q n w N js ys →
      Tape q n w N (j :: js) (xs ++ ys)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
