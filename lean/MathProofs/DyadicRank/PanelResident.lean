import MathProofs.DyadicRank.PanelOpen

/-! Charge a single opening of the entire tree at a good prime.
Every stored kernel has the same value as in the unpriced archive. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier Finset
variable {n p d r b q : ℕ} {vs : List (Fin n)} {N : Input n}

def decodeTree (b q w α : ℕ) [Fact q.Prime] (v : Image n) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs → Store (Fin n) (ZMod q) d × ℕ
  | 0, vs, _, _ =>
    let f := wordProbe v.mem v.host
    ((fun x y => ((f x y).1 : ZMod q)),
      ∑ x ∈ vs.toFinset, ∑ y ∈ vs.toFinset, ((f x y).2*traffic w + transfer α b))
  | d+1, vs, p, f =>
    let a := v.mem.read (p-1)
    let e := v.mem.read p
    let l := decodeTree b q w α v d (left vs) a.1 f.1
    let u := decodeTree b q w α v d (right vs) a.2 f.2.1
    let x := openPanel b q w α v.mem e.1 (left vs) (right vs) f.2.2.1
    let y := openPanel b q w α v.mem e.2 (right vs) (left vs) f.2.2.2
    (⟨l.1,u.1,x.1,y.1⟩,l.2+u.2+x.2+y.2+2*traffic w)

def opening (n b w α r d a : ℕ) :=
  a*binaryFee n b w α + d*a*(sourceFee n b α r + targetFee n b w α r) +
    directoryFee d*(openFixed n b α r + traffic w)

variable [Fact q.Prime]

set_option maxHeartbeats 800000 in
theorem decodeTree_spec (hb : q ≤ 2^b) (w α : ℕ) (v : Image n) (f : Tree d vs)
    (hg : q.Coprime (divisors d vs f)) (hd : vs.length ≤ 2^d)
    (hf : Fits r d (factors (ZMod q) v d vs p f)) :
    (decodeTree b q w α v d vs p f).1 = factors (ZMod q) v d vs p f ∧
    (decodeTree b q w α v d vs p f).2 ≤ opening n b w α r d vs.length := by
  induction d generalizing vs p with
  | zero =>
    constructor
    · rw [decodeTree,factors]
      funext x y
      simp only [wordProbe_spec,lookup]
      split <;> simp
    · have ha : vs.toFinset.card ≤ 1 := vs.toFinset_card_le.trans (by simpa using hd)
      have hm : vs.toFinset.card * vs.toFinset.card ≤ vs.length :=
        (Nat.mul_le_mul_left _ ha).trans (by simpa using vs.toFinset_card_le)
      simp only [decodeTree,wordProbe_spec,sum_const,Nat.nsmul_eq_mul,opening,directoryFee,
        Nat.zero_mul,Nat.add_zero,binaryFee]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hm
  | succ d ih =>
    simp only [factors,Fits,reopen_length] at hf
    simp only [divisors,Nat.coprime_mul_iff_right] at hg
    obtain ⟨⟨hl,hu⟩,hx,hy⟩ := hg
    rw [pow_succ] at hd
    obtain ⟨el,cl⟩ := ih f.1 hl (by rw [left,List.length_take]; omega) hf.2.2.1
    obtain ⟨eu,cu⟩ := ih f.2.1 hu (by rw [right,List.length_drop]; omega) hf.2.2.2
    have ex := openPanel_spec hb w α v.mem (v.mem.read p).1 _ (right vs) f.2.2.1 hx
    have ey := openPanel_spec hb w α v.mem (v.mem.read p).2 _ (left vs) f.2.2.2 hy
    have cx := panelCharge_le b w α (left vs) (right vs) f.2.2.1 hf.1
    have cy := panelCharge_le b w α (right vs) (left vs) f.2.2.2 hf.2.1
    constructor
    · simp only [decodeTree,factors,el,eu,ex,ey]
      rfl
    · simp only [decodeTree,ex,ey]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cl cu) cx) cy)
        (2*traffic w)).trans_eq ?_
      rw [show vs.length = (left vs).length + (right vs).length by
        rw [← List.length_append,join]]
      unfold opening
      rw [directoryFee]
      ring

/-- Value, width and cost for the actual panels, including any ties in the ballot. -/
theorem decodeBoards_spec {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hb : q ≤ 2^b) (w α : ℕ) (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards α o v))) :
    let z := decodeTree b q w α v (depth o) o.vertices v.root (boards α o v)
    Holds (edge (ZMod q) N) (depth o) o.vertices z.1 ∧ Fits r (depth o) z.1 ∧
    z.2 ≤ opening n b w α r (depth o) n := by
  have hf := capture_fits (ZMod q) α v e.tree hr
  obtain ⟨he,hc⟩ := decodeTree_spec hb w α v (boards α o v) hg
    (Nat.le_pow_clog (by decide) _) hf
  rw [length_eq] at hc
  dsimp only
  rw [he]
  exact ⟨capture_holds α e e.tree hg,hf,hc⟩

end DyadicRank.Cache.Slots
