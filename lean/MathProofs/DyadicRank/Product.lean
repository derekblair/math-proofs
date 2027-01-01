import MathProofs.DyadicRank.Hierarchy

/-! Product of two stored hierarchies. Each cross block adds two skinny
products. A diagonal block recursively multiplies its children and then
propagates the low-rank correction, including at the dense leaves. -/
noncomputable section
namespace DyadicRank.Hier
open Finset
variable {V K : Type} [CommRing K] [DecidableEq V]

theorem congr_ok {A B : Kernel V K} (d : ℕ) (vs : List V) (a : Store V K d)
    (h : Holds A d vs a) (he : ∀ x ∈ vs.toFinset, ∀ y ∈ vs.toFinset, A x y = B x y) :
    Holds B d vs a := by
  induction d generalizing vs with
  | zero => exact fun i hi j hj => (h i hi j hj).trans (he i hi j hj)
  | succ d ih =>
    rw [partition] at he
    obtain ⟨hl,hr,hx,hy⟩ := h
    refine ⟨ih _ _ hl ?_, ih _ _ hr ?_, ?_, ?_⟩
    · exact fun i hi j hj => he _ (mem_union_left _ hi) _ (mem_union_left _ hj)
    · exact fun i hi j hj => he _ (mem_union_right _ hi) _ (mem_union_right _ hj)
    · exact fun i hi j hj => (hx _ hi _ hj).trans (he _ (mem_union_left _ hi) _ (mem_union_right _ hj))
    · exact fun i hi j hj => (hy _ hi _ hj).trans (he _ (mem_union_right _ hi) _ (mem_union_left _ hj))

def off (d : ℕ) (l r : List V) (a b : Store V K d) (u v : Strip V K) :=
  send (mv d l a) v ++ rev (send (mv d r (flip d b)) (rev u))

def corr (r : List V) (u v : Strip V K) := send (act r.toFinset u) v

def product : (d : ℕ) → List V → Store V K d → Store V K d → Store V K d
  | 0, vs, a, b => combine a b vs.toFinset
  | d+1, vs, a, b =>
    let l := left vs
    let r := right vs
    ⟨update d (product d l a.ll b.ll) (corr r a.lr b.rl),
     update d (product d r a.rr b.rr) (corr l a.rl b.lr),
     off d l r a.ll b.rr a.lr b.lr, off d r l a.rr b.ll a.rl b.rl⟩

private theorem off_ok (A B : Kernel V K) (d : ℕ) (l r : List V) (a b : Store V K d)
    (u v : Strip V K) (nl : l.Nodup) (nr : r.Nodup)
    (ha : Holds A d l a) (hb : Holds B d r b)
    (hu : ∀ x ∈ l.toFinset, ∀ y ∈ r.toFinset, entry u x y = A x y)
    (hv : ∀ x ∈ l.toFinset, ∀ y ∈ r.toFinset, entry v x y = B x y)
    (x : V) (hx : x ∈ l.toFinset) (y : V) (hy : y ∈ r.toFinset) :
    entry (off d l r a b u v) x y =
      combine A B l.toFinset x y + combine A B r.toFinset x y := by
  rw [off, entry_add, entry_rev,
    send_eq l.toFinset _ _ A _ _ (fun z => mv_ok A d l a nl ha z x hx),
    send_eq r.toFinset _ _ (fun i j => B j i) _ _
      (fun z => mv_ok _ d r _ nr (flip_ok B d r b hb) z y hy)]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by rw [hv i hi y hy]
  · exact sum_congr rfl fun i hi => by rw [entry_rev, hu x hx i hi, mul_comm]

private theorem corr_ok (A B : Kernel V K) (l r : List V) (u v : Strip V K)
    (hu : ∀ x ∈ l.toFinset, ∀ y ∈ r.toFinset, entry u x y = A x y)
    (hv : ∀ y ∈ r.toFinset, ∀ x ∈ l.toFinset, entry v y x = B y x)
    (x : V) (hx : x ∈ l.toFinset) (y : V) (hy : y ∈ l.toFinset) :
    entry (corr r u v) x y = combine A B r.toFinset x y := by
  rw [corr, send_eq r.toFinset _ _ (entry u) _ _ (fun z => act_eq _ _ _ _)]
  exact sum_congr rfl fun i hi => by rw [hu x hx i hi, hv i hi y hy]

theorem product_ok (A B : Kernel V K) (d : ℕ) (vs : List V) (a b : Store V K d)
    (hn : vs.Nodup) (ha : Holds A d vs a) (hb : Holds B d vs b) :
    Holds (combine A B vs.toFinset) d vs (product d vs a b) := by
  induction d generalizing vs with
  | zero =>
    intro x hx y hy
    rw [product]
    exact sum_congr rfl fun i hi => by rw [ha x hx i hi, hb i hi y hy]
  | succ d ih =>
    obtain ⟨al,ar,ax,ay⟩ := ha
    obtain ⟨bl,br,bx,by'⟩ := hb
    obtain ⟨nl,nr,hj⟩ := shores hn
    have he (x y : V) : combine A B vs.toFinset x y =
        combine A B (left vs).toFinset x y + combine A B (right vs).toFinset x y := by
      rw [partition, combine, sum_union hj]
      rfl
    simp only [product, Holds]
    refine ⟨congr_ok _ _ _ (update_ok _ _ _ _ (ih _ _ _ nl al bl) _) ?_,
      congr_ok _ _ _ (update_ok _ _ _ _ (ih _ _ _ nr ar br) _) ?_, ?_, ?_⟩
    · intro i hi j hj'
      rw [corr_ok A B _ _ _ _ ax by' i hi j hj', he]
    · intro i hi j hj'
      rw [corr_ok A B _ _ _ _ ay bx i hi j hj', he, add_comm]
    · intro i hi j hj'
      exact (off_ok A B _ _ _ _ _ _ _ nl nr al br ax bx i hi j hj').trans (he i j).symm
    · intro i hi j hj'
      rw [he, add_comm]
      exact off_ok A B _ _ _ _ _ _ _ nr nl ar bl ay by' i hi j hj'

end DyadicRank.Hier
