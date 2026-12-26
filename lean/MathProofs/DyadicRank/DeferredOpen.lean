import MathProofs.DyadicRank.DeferredFeed
import MathProofs.DyadicRank.DeferredTree

/-! One opening per screened prime. The per-row rate is quadratic
in the basis bound, with no integer coefficient recovery. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse Hier Finset
variable {n p d r b q : ℕ} {vs : List (Fin n)} {N : Input n}

def sourceRate (n b α r : ℕ) :=
  let k := bits (limit (Fin n))
  feedRate b k r + 2*r*transfer α k + transfer α (height n) + r*scaleFee b α

def fixed (n b α r : ℕ) := b + openFixed n b α r

theorem blockFee_le (b w α : ℕ) (xs ys : List (Fin n)) (a : Panel xs)
    (hr : (keys a.z.ids).card ≤ r) :
    blockFee n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card ≤
      fixed n b α r + xs.length*sourceRate n b α r + ys.length*targetFee n b w α r := by
  let s := (keys a.z.ids).card
  let k := bits (limit (Fin n))
  have ha : s ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ (keys a.z.ids)
  have hx := xs.toFinset_card_le
  have hs := ha.trans hx
  have hi : openFixed n b α s ≤ openFixed n b α r := by
    have hk := Nat.succ_le_succ (span_mono n hr)
    unfold openFixed reciprocalFee transfer
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _)
      (Nat.succ_le_succ (Nat.add_le_add_right hk _))
  have hf := (feedFee_le b k _ _ _ ha hr).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _)
  have hread := Nat.mul_le_mul_right (transfer α k)
    (Nat.add_le_add (Nat.mul_le_mul hs hr) (Nat.mul_le_mul hx hr))
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hf hread) hi) (Nat.mul_le_mul_right _ hs))
    (Nat.mul_le_mul hx (Nat.mul_le_mul_right _ hr)))
    (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ ys.toFinset_card_le))).trans_eq ?_
  dsimp only [sourceRate,fixed,targetFee,k]
  ring

def openTree (b q w α : ℕ) [Fact q.Prime] (v : Image n) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Archive d vs → Store (Fin n) (ZMod q) d × ℕ
  | 0, vs, _, _ =>
    let f := wordProbe v.mem v.host
    ((fun x y => ((f x y).1 : ZMod q)),
      ∑ x ∈ vs.toFinset, ∑ y ∈ vs.toFinset, ((f x y).2*traffic w + transfer α b))
  | d+1, vs, p, f =>
    let a := v.mem.read (p-1)
    let e := v.mem.read p
    let l := openTree b q w α v d (left vs) a.1 f.1
    let u := openTree b q w α v d (right vs) a.2 f.2.1
    let x := openBlock b q w α v.mem e.1 (left vs) (right vs) f.2.2.1
    let y := openBlock b q w α v.mem e.2 (right vs) (left vs) f.2.2.2
    (⟨l.1,u.1,x.1,y.1⟩,l.2+u.2+x.2+y.2+2*traffic w)

def openFee (n b w α r d a : ℕ) :=
  a*binaryFee n b w α + d*a*(sourceRate n b α r + targetFee n b w α r) +
    directoryFee d*(fixed n b α r + traffic w)

variable [Fact q.Prime]

set_option maxHeartbeats 800000 in
theorem openTree_spec (hb : q ≤ 2^b) (w α : ℕ) (v : Image n)
    (t : Represents v.mem d p (route N d vs).1) (hr : bounded (host N) r d vs)
    (hg : q.Coprime (divisors d vs (capture 0 v.mem d vs p))) (hd : vs.length ≤ 2^d) :
    let a := openTree b q w α v d vs p (snapshot v.mem d vs p)
    a.1 = factors (ZMod q) v d vs p (capture 0 v.mem d vs p) ∧
      a.2 ≤ openFee n b w α r d vs.length := by
  induction d generalizing vs p with
  | zero =>
    constructor
    · simp only [openTree,factors]
      funext x y
      simp only [wordProbe_spec,lookup]
      split <;> simp
    · have ha : vs.toFinset.card ≤ 1 := vs.toFinset_card_le.trans (by simpa using hd)
      have hm : vs.toFinset.card * vs.toFinset.card ≤ vs.length :=
        (Nat.mul_le_mul_left _ ha).trans (by simpa using vs.toFinset_card_le)
      simp only [openTree,wordProbe_spec,sum_const,Nat.nsmul_eq_mul,openFee,directoryFee,
        Nat.zero_mul,Nat.add_zero,binaryFee]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hm
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    simp only [capture,divisors,Nat.coprime_mul_iff_right] at hg
    obtain ⟨⟨gl,gu⟩,gx,gy⟩ := hg
    rw [pow_succ] at hd
    obtain ⟨el,cl⟩ := ih t.2.1 hl gl (by rw [left,List.length_take]; omega)
    obtain ⟨eu,cu⟩ := ih t.2.2.1 hu gu (by rw [right,List.length_drop]; omega)
    obtain ⟨ex,cx⟩ := openBlock_spec hb w α t.2.2.2.1 gx
    obtain ⟨ey,cy⟩ := openBlock_spec hb w α t.2.2.2.2 gy
    have ax := cx.trans (blockFee_le b w α (left vs) (right vs)
      (chosenRun 0 v.mem (v.mem.read p).1 (left vs)).1 (chosen_rank t.2.2.2.1 hx))
    have ay := cy.trans (blockFee_le b w α (right vs) (left vs)
      (chosenRun 0 v.mem (v.mem.read p).2 (right vs)).1 (chosen_rank t.2.2.2.2 hy))
    constructor
    · simp only [openTree,snapshot,factors,capture,el,eu,ex,ey]
      rfl
    · simp only [openTree,snapshot]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cl cu) ax) ay)
        (2*traffic w)).trans_eq ?_
      rw [show vs.length = (left vs).length + (right vs).length by
        rw [← List.length_append,join]]
      unfold openFee
      rw [directoryFee]
      ring

theorem openSnapshot_spec {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hb : q ≤ 2^b) (w α : ℕ) (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v))) :
    let a := openTree b q w α v (depth o) o.vertices v.root
      (snapshot v.mem (depth o) o.vertices v.root)
    Holds (edge (ZMod q) N) (depth o) o.vertices a.1 ∧ Fits r (depth o) a.1 ∧
    a.2 ≤ openFee n b w α r (depth o) n := by
  obtain ⟨he,hc⟩ := openTree_spec hb w α v e.tree hr hg (Nat.le_pow_clog (by decide) _)
  rw [length_eq] at hc
  dsimp only
  rw [he]
  exact ⟨capture_holds 0 e e.tree hg,capture_fits (ZMod q) 0 v e.tree hr,hc⟩

end DyadicRank.Cache.Slots.Deferred
