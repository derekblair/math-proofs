import MathProofs.DyadicRank.DeferredBlock

/-! Build the count arrays on the routed input. A determinant-only view
supplies the existing framed product without computing any numerator. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse Finset
variable {n p d r : ℕ} {h : Heap n} {N : Input n} {vs : List (Fin n)}

def Archive : ℕ → List (Fin n) → Type
  | 0, _ => Unit
  | d+1, vs => Archive d (left vs) × Archive d (right vs) × Block (left vs) × Block (right vs)

def snapshot (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Archive d vs
  | 0, _, _ => ()
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    (snapshot h d (left vs) a.1,snapshot h d (right vs) a.2,
      reference h b.1 (left vs),reference h b.2 (right vs))

def build (w : ℕ) (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Archive d vs × ℕ
  | 0, _, _ => ((),0)
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    let l := build w h d (left vs) a.1
    let u := build w h d (right vs) a.2
    let x := saveBlock w h b.1 (left vs)
    let y := saveBlock w h b.2 (right vs)
    ((l.1,u.1,x.1,y.1),l.2+u.2+x.2+y.2+2*traffic w)

def treeFee (n w r d a m : ℕ) :=
  m * arcRate n w r + d*a * rowRate n w r + directoryFee d*(fixedFee n r+traffic w)

theorem build_spec (w : ℕ) (t : Represents h d p (route N d vs).1)
    (hr : bounded (host N) r d vs) (hp : 1 ≤ r) (hn : vs.Nodup) :
    (build w h d vs p).1 = snapshot h d vs p ∧
    (build w h d vs p).2 ≤ treeFee n w r d vs.toFinset.card (arcs N vs.toFinset vs.toFinset) := by
  induction d generalizing vs p with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    obtain ⟨nl,nu,hj⟩ := shores hn
    obtain ⟨el,cl⟩ := ih t.2.1 hl nl
    obtain ⟨eu,cu⟩ := ih t.2.2.1 hu nu
    constructor
    · rw [build,snapshot]
      have e := congrArg₂ Prod.mk (saveBlock_eq w t.2.2.2.1) (saveBlock_eq w t.2.2.2.2)
      exact congrArg₂ Prod.mk el (congrArg₂ Prod.mk eu e)
    · rw [build]
      have cx := saveBlock_le w t.2.2.2.1 hx hp
      have cy := saveBlock_le w t.2.2.2.2 hy hp
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cl cu) cx) cy)
        (2*traffic w)).trans_eq ?_
      unfold treeFee
      rw [← Sparse.partition vs,arcs_split N hj,card_union_of_disjoint hj,directoryFee]
      ring

def save (w : ℕ) (o : Order (Fin n)) (v : Image n) :=
  let z := build w v.mem (depth o) o.vertices v.root
  (z.1,v.mem.ticks*traffic w + bankCharge n + z.2)

def saveFee (n m r : ℕ) :=
  let w := word n m
  setup n m*traffic w + bankBudget n + treeFee n w r (height n) n m

theorem save_spec (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) :
    let v := restore n (Arena.compile o N)
    let t := save (word n (Arena.entries N)) o v
    t.1 = snapshot v.mem (depth o) o.vertices v.root ∧ t.2 ≤ saveFee n (Arena.entries N) r := by
  have e := (compiled o N).1
  let w := word n (Arena.entries N)
  obtain ⟨he,hc⟩ := build_spec w e.tree hr hp o.nodup
  have ha : arcs N univ univ ≤ Arena.entries N :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  rw [o.covers,card_univ,Fintype.card_fin] at hc
  refine ⟨he,Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ e.cost) (bank_le n))
    (hc.trans ?_)⟩
  rw [depth_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _) _

def header {xs : List (Fin n)} (a : Block xs) : Board n xs.toFinset :=
  ⟨a.z.ids,a.divisor,#[]⟩

def headers : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → Forest d vs
  | 0, _, _ => ()
  | d+1, vs, f =>
    (headers d (left vs) f.1,headers d (right vs) f.2.1,header f.2.2.1,header f.2.2.2)

/-- The original signed arrays are irrelevant to both product and weight. -/
theorem headers_spec (h : Heap n) (d : ℕ) (vs : List (Fin n)) (p : ℕ) :
    let g := headers d vs (snapshot h d vs p)
    let f := capture 0 h d vs p
    product d vs g = divisors d vs f ∧
      exclusionWeight d vs g = exclusionWeight d vs (Slots.view d vs f) := by
  induction d generalizing vs p with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨hl,wl⟩ := ih (left vs) (h.read (p-1)).1
    obtain ⟨hu,wu⟩ := ih (right vs) (h.read (p-1)).2
    constructor
    · simp only [snapshot,capture,headers,product,divisors,hl,hu,header,reference,retainCounts]
    · simp only [snapshot,capture,headers,Slots.view,exclusionWeight,wl,wu,header,reference,
        retainCounts,Slots.payload]

def form (A d : ℕ) (vs : List (Fin n)) (f : Archive d vs) :=
  let g := headers d vs f
  let r := exclusionRun Fermat.framed d vs g
  let log := exclusionLog d vs g
  (r.1,r.2 + (log.sum + A * log.length) + (2 * 2^d - 1))

def productFee (n A d a : ℕ) :=
  let W := panelWeight n d a
  3*d*Fermat.framedRate W + ((4*d+1)*W + A*(10*2^d)) + 2*2^d

theorem form_spec (A : ℕ) (t : Represents h d p (route N d vs).1) :
    let f := snapshot h d vs p
    (form A d vs f).1 = divisors d vs (capture 0 h d vs p) ∧
      (form A d vs f).2 ≤ productFee n A d vs.length := by
  intro f
  let g := headers d vs f
  obtain ⟨he,hw⟩ := headers_spec h d vs p
  have ht : exclusionWeight d vs g ≤ panelWeight n d vs.length := hw.trans_le (view_weight 0 t)
  refine ⟨(exclusionRun_spec Fermat.framed d vs g).1.trans he,
    (exclusionRun_laid Fermat.framed A d vs g).trans
      ((exclusionLaid_le Fermat.framedRate_spec A d vs g).trans ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Fermat.framedRate_spec.mono ht))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)) _

end DyadicRank.Cache.Slots.Deferred
