import MathProofs.DyadicRank.StoredArchiveScan

/-! Multiply a single archived coefficient row by a queried
support column. The read uses only the two headers and the final
packet, with no retained indices outside the file. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)
open Lookup (Packed)

def term (q w i y : ℕ) (u : Header) (b : Bank) (k : ℕ) :=
  let c := fetch w (u.leftAt+w*(u.rank*i+k)) b
  let a := Lookup.query u.keysAt w u.hits (y*u.rank+k) b
  (c.1.val%q*a.1%q,c.2+a.2)

def query (q s w x i y : ℕ) (b : Bank) :=
  let u := header s w x b
  let t := Project.sumWords q (term q w i y u b) u.rank
  (t.1,u.probes+t.2)

variable {q n w s : ℕ} [Fact q.Prime] {N : Rows} {js : List Job} {j : Job}
  {b : Bank} {xs : List ℕ}

theorem multiply {u : Header} {x : ℕ} {B : Matrix (Fin u.rank) (Fin n) (ZMod q)}
    (hb : Project.Matches u.keysAt w u.hits b B) (i : Fin x) (y : Fin n) :
    let z := Project.sumWords q (term q w i.val y.val u b) u.rank
    z.1 = ((matrix q x u.rank u.leftAt w b * B) i y).val ∧
      z.2 ≤ u.rank*(w+Project.lookupFee w u.hits) := by
  rw [Matrix.mul_apply]
  refine Project.sum_spec (fun k => matrix q x u.rank u.leftAt w b i k * B k y) ?_
  intro k
  simp only [term,hb k y,matrix,Matrix.of_apply,ZMod.val_mul,ZMod.val_natCast,fetch_probes]
  exact ⟨trivial,Nat.add_le_add_left (Lookup.probes ..) _⟩

theorem query_spec (hv : Valid q n w N j xs) (hp : Packed s w b xs)
    (i : Fin j.rows.length) (y : Fin n) :
    let z := query q s w j.size i.val y.val b
    let A := panel (ZMod q) n N j.target j.rows
    z.1 = (A i y).val ∧
      z.2 ≤ 2*w+A.rank*(w+Project.lookupFee w (header s w j.size b).hits) := by
  obtain ⟨ha,_,hc,B,hb,he⟩ := hv s b hp
  obtain ⟨hx,ht⟩ := multiply hb i y
  rw [he] at hx
  rw (occs := .pos [2]) [ha] at ht
  exact ⟨hx,Nat.add_le_add hc.le ht⟩

theorem locate_packet {tail : List Job} (ht : Tape q n w N (js ++ j :: tail) xs)
    (hp : Packed s w b xs) :
    ∃ ys, Valid q n w N j ys ∧ Packed (scan w b js s).1 w b ys ∧
      (scan w b js s).2 = 2*w*js.length := by
  induction js generalizing xs s with
  | nil =>
    cases ht with
    | cons hv _ => exact ⟨_,hv,(Emit.packed_append.mp hp).1,by simp [scan]⟩
  | cons a js ih =>
    cases ht with
    | cons hv ht =>
      obtain ⟨hu,hw⟩ := Emit.packed_append.mp hp
      obtain ⟨_,he,hc,_⟩ := hv s b hu
      obtain ⟨ys,hy,hp',hy'⟩ := ih ht hw
      rw [scan,he,hc]
      exact ⟨ys,hy,hp',by rw [List.length_cons,Nat.mul_succ,hy',Nat.add_comm (2*w) (2*w*js.length)]⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
