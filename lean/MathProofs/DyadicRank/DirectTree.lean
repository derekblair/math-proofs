import MathProofs.DyadicRank.DirectSlice

/-! Open the hierarchy directly on the tape. The node invariant gives
the segment occupied by its subtree, including empty trailing slices. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
variable {n B q L p d r start : ℕ} {vs : List (Fin n)} {N : Input n}

def openTape (E : Shared.Engine) (B q w α : ℕ) (v : Image n) (mem : Array (CellWord n)) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Guide L d vs → Store (Fin n) (ZMod q) d × ℕ
  | 0, vs, _, _ =>
    let f := wordProbe v.mem v.host
    ((fun x y => ((f x y).1 : ZMod q)),
      ∑ x ∈ vs.toFinset, ∑ y ∈ vs.toFinset, ((f x y).2*traffic w + transfer α B))
  | d+1, vs, p, g =>
    let a := v.mem.read (p-1)
    let e := v.mem.read p
    let l := openTape E B q w α v mem d (left vs) a.1 g.1
    let u := openTape E B q w α v mem d (right vs) a.2 g.2.1
    let x := openSlice E B q w α v.mem e.1 (left vs) (right vs) mem g.2.2.1
    let y := openSlice E B q w α v.mem e.2 (right vs) (left vs) mem g.2.2.2
    (⟨l.1,u.1,x.1,y.1⟩,l.2+u.2+x.2+y.2+2*traffic w)

def treeLimit (n B w α L r d a : ℕ) :=
  a*binaryFee n B w α + d*a*(sourceFee n B α L r + targetFee n B w α r) +
    directoryFee d*(constantFee n B α L + traffic w)

variable [Fact q.Prime]

set_option maxHeartbeats 1200000 in
theorem openTape_spec (hb : q ≤ 2^B) (hlift : searchLimit (side n+18) ≤ 2^B)
    (w α : ℕ) (v : Image n) (t : Represents v.mem d p (route N d vs).1)
    (hr : bounded (host N) r d vs) (hg : q.Coprime (divisors d vs (capture 0 v.mem d vs p)))
    (hd : vs.length ≤ 2^d) {mem : Array (CellWord n)}
    (hs : Segment L mem start (flatten d vs (snapshot v.mem d vs p))) :
    let g := guide L d vs start (snapshot v.mem d vs p)
    let z := openTape (opener n B q α) B q w α v mem d vs p g
    z.1 = factors (ZMod q) v d vs p (capture 0 v.mem d vs p) ∧
      z.2 ≤ treeLimit n B w α L r d vs.length := by
  induction d generalizing vs p start with
  | zero =>
    constructor
    · simp only [openTape,factors]
      funext x y
      simp only [wordProbe_spec,lookup]
      split <;> simp
    · have ha : vs.toFinset.card ≤ 1 := vs.toFinset_card_le.trans (by simpa using hd)
      have hm : vs.toFinset.card * vs.toFinset.card ≤ vs.length :=
        (Nat.mul_le_mul_left _ ha).trans (by simpa using vs.toFinset_card_le)
      simp only [openTape,wordProbe_spec,sum_const,Nat.nsmul_eq_mul,treeLimit,directoryFee,
        Nat.zero_mul,Nat.add_zero,binaryFee]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hm
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    simp only [capture,divisors,Nat.coprime_mul_iff_right] at hg
    obtain ⟨⟨gl,gu⟩,gx,gy⟩ := hg
    rw [pow_succ] at hd
    simp only [snapshot,flatten] at hs
    obtain ⟨habx,sy⟩ := segments hs
    obtain ⟨hab,sx⟩ := segments habx
    obtain ⟨sa,sb⟩ := segments hab
    simp only [List.length_append,← Nat.add_assoc] at sx sy
    obtain ⟨el,cl⟩ := ih t.2.1 hl gl (by rw [left,List.length_take]; omega) sa
    obtain ⟨eu,cu⟩ := ih t.2.2.1 hu gu (by rw [right,List.length_drop]; omega) sb
    obtain ⟨ex,cx⟩ := openSlice_spec hb hlift w α t.2.2.2.1 hx gx sx
    obtain ⟨ey,cy⟩ := openSlice_spec hb hlift w α t.2.2.2.2 hy gy sy
    constructor
    · simp only [openTape,snapshot,guide,factors,capture,el,eu,ex,ey]
      rfl
    · simp only [openTape,snapshot,guide]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cl cu) cx) cy)
        (2*traffic w)).trans_eq ?_
      rw [show vs.length = (left vs).length + (right vs).length by
        rw [← List.length_append,join]]
      unfold treeLimit
      rw [directoryFee]
      ring

def opening (n b w α r d : ℕ) :=
  let B := MomentGrid.bits (side n) b
  MomentGrid.setup (side n) B + treeLimit n B w α (tapeWidth n d) r d n + 2

theorem openWritten_spec {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    {b : ℕ} (hb : q ≤ 2^b) (w α : ℕ) (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let B := MomentGrid.bits (side n) b
    let a := writeTape α (tapeWidth n (depth o)) (depth o) o.vertices
      (snapshot v.mem (depth o) o.vertices v.root)
    let z := openTape (opener n B q α) B q w α v a.1 (depth o) o.vertices v.root a.2.1
    Holds (edge (ZMod q) N) (depth o) o.vertices z.1 ∧ Fits r (depth o) z.1 ∧
    MomentGrid.setup (side n) B + z.2 + 2 ≤ opening n b w α r (depth o) := by
  let B := MomentGrid.bits (side n) b
  have hB : q ≤ 2^B := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hl : searchLimit (side n+18) ≤ 2^B :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  obtain ⟨_,hs,hd,_⟩ := writeTape_spec α _ (snapshot_fits o v e)
  obtain ⟨he,hc⟩ := openTape_spec hB hl w α v e.tree hr hg (Nat.le_pow_clog (by decide) _) hs
  rw [length_eq] at hc
  dsimp only
  rw [hd,he]
  exact ⟨capture_holds 0 e e.tree hg,capture_fits (ZMod q) 0 v e.tree hr,
    Nat.add_le_add_right (Nat.add_le_add_left hc _) _⟩

end DyadicRank.Cache.Slots.Deferred.Direct
