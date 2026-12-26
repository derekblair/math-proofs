import MathProofs.DyadicRank.ProjectionReserve

/-! Borrow the completed prefix for one query. The workspace returned
by the pass is the input of the next pass. Neither the hierarchy nor
its reader needs to survive that next write. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open Shared.Ram (Mem)
variable {n L d : ℕ} {vs : List (Fin n)}
variable {o : Order (Fin n)} {N : Input n} {v : Image n}

def liveOpen (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (g : Guide L d vs) (a : Mem) : (Store (Fin n) (ZMod q) d × ℕ) × Mem :=
  let z := (pass (engines n B q α) B q α mem d vs g).run a
  let t := storedTree q v (rawWord z.1) d vs v.root g
  ((t,MomentGrid.setup (side n) B + (z.2+otherWork B w α d vs g)),z.1)

/-- Specification only. The computed fee in liveOpen uses the returned
charge of the pass, with no call to the reference projection. -/
def modelOpen (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n))
    (g : Guide L d vs) :=
  let E := engines n B q α
  let t := openTape E.1 B q w α v mem d vs v.root g
  let p := pass E B q α mem d vs g
  (t.1,MomentGrid.setup (side n) B + (p.price ()+otherWork B w α d vs g))

/-- The old contents are unrestricted. Even before screening, the
observed pair is independent of them and the array keeps its size. -/
theorem liveOpen_eq (e : Ready o N v) (B q w α : ℕ) (a : Mem) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let z := liveOpen B q w α v u.1 u.2.1 a
    required u.1 u.2.1 ≤ a.size →
      z.1 = modelOpen B q w α v u.1 u.2.1 ∧ z.2.size = a.size := by
  intro d u z ha
  let E := engines n B q α
  let p := pass E B q α u.1 d o.vertices u.2.1
  obtain ⟨he,_,hc,ht⟩ := (directory_pass e B q α).2 a ha
  have hread := hc (rawWord (p.run a).1) (fun _ _ _ => rfl)
  have hstore := storedTree_eq E B q w α v u.1 v.root u.2.1 _ hread
  exact ⟨Prod.ext hstore (congrArg (fun k =>
    MomentGrid.setup (side n) B + (k+otherWork B w α d o.vertices u.2.1)) ht),he.size⟩

theorem modelOpen_spec (e : Ready o N v) {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b)
    (w α : ℕ) (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let z := modelOpen B q w α v u.1 u.2.1
    Holds (edge (ZMod q) N) d o.vertices z.1 ∧ Fits r d z.1 ∧
      z.2 ≤ opening n b w α r d := by
  intro d B u z
  let E := engines n B q α
  let p := pass E B q α u.1 d o.vertices u.2.1
  obtain ⟨hh,hf,ht⟩ := openWritten_spec e hb w α hr hg
  have hs : p.price () + otherWork B w α d o.vertices u.2.1 ≤
      (openTape E.1 B q w α v u.1 d o.vertices v.root u.2.1).2 := by
    rw [tape_split E]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact ⟨hh,hf,(Nat.add_le_add_left hs (MomentGrid.setup (side n) B)).trans
    ((Nat.le_add_right _ 2).trans ht)⟩

/-- At the reserved length every answer address and value fits, and
all slots above the exact requirement keep their previous contents. -/
theorem liveOpen_space (e : Ready o N v) {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b)
    (w α : ℕ) (hr : bounded (host N) r (depth o) o.vertices) (a : Mem) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let addr := ramWidth n d α
    let s := reserveTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let z := liveOpen B q w addr v s.1.1 s.1.2.1 a
    a.size = s.2.1.val →
      z.2.size = s.2.1.val ∧ z.2.size ≤ d*n*r+Shared.capacity n r ∧ z.2.size < 2^addr ∧
      (∀ i < s.1.1.size, i < z.2.size ∧ rawWord z.2 i < q ∧ rawWord z.2 i < 2^B) ∧
      ∀ i, required s.1.1 s.1.2.1 ≤ i → z.2[i]? = a[i]? := by
  intro d B addr s result ha
  let u := writeTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  let z := liveOpen B q w addr v u.1 u.2.1 a
  obtain ⟨he,_,_,hl,hu⟩ := reserveTape_spec e hr α
  have hs : s.1 = u := he
  dsimp only [result]
  rw [hs]
  have hfit : required u.1 u.2.1 ≤ a.size := hl.trans_eq ha.symm
  obtain ⟨hc,hraw,_,_⟩ := (directory_pass e B q addr).2 a hfit
  have hz : z.2.size = s.2.1.val := hc.size.trans ha
  have hw : q ≤ 2^B := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hp : searchLimit (side n+18) ≤ 2^B :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  refine ⟨hz,hz.trans_le hu,hz.trans_lt s.2.1.isLt,?_,fun i hi => hc.same i (Or.inr hi)⟩
  intro i hi
  have hq : rawWord z.2 i < q := hraw i (Nat.zero_le _) hi (Fact.out : q.Prime) hw hp
  have hm : u.1.size ≤ s.2.1.val := (Nat.le_add_right _ _).trans hl
  exact ⟨hi.trans_le (hm.trans_eq hz.symm),hq,hq.trans_le hw⟩

/-- Exact comparison with a fresh zero array followed by a compact
copy. The old opening's size fetch is external to openSized. -/
theorem liveOpen_compact (e : Ready o N v) {b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b)
    (w α : ℕ) (a : Mem) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let L := tapeWidth n d
    let u := writeTape α L d o.vertices (snapshot v.mem d o.vertices v.root)
    let x := liveOpen B q w α v u.1 u.2.1 a
    required u.1 u.2.1 ≤ a.size →
      openSized B q w α v u.1 u.2.1 a.size 0 =
        (x.1.1,x.1.2+a.size*transfer α B+answerFee B α L u.1.size) := by
  intro d B L u x ha
  let fresh : Mem := Array.replicate a.size 0
  have hf : required u.1 u.2.1 ≤ fresh.size := by simpa [fresh] using ha
  obtain ⟨_,_,hc,ht,hw⟩ := directory_answers e hb α fresh hf
  have he := storedTree_eq (engines n B q α) B q w α v u.1 v.root u.2.1 _ hc
  have hx : x.1 = modelOpen B q w α v u.1 u.2.1 := (liveOpen_eq e B q w α a ha).1
  rw [hx]
  apply Prod.ext
  · exact he
  · exact congrArg₂ Nat.add (congrArg (fun k : ℕ =>
      MomentGrid.setup (side n) B + (k+otherWork B w α d o.vertices u.2.1) +
        a.size*transfer α B) ht) hw

end DyadicRank.Cache.Slots.Deferred.Direct
