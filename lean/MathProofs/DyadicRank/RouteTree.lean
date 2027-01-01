import MathProofs.DyadicRank.RouteBlock

/-! Preprocess a graph with dense IDs and arbitrary vertex order.
Rescan each original list once per level. Both directed panels are
kept, with no dependence on the primes or the unary weights. -/
namespace DyadicRank.Route
open Finset
variable {n : ℕ}

structure Split (n : ℕ) (T : Type) where
  ll : T
  rr : T
  lr : Panel n
  rl : Panel n

def Tables (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => Split n (Tables n d)

def route (N : Input n) : (d : ℕ) → List (Fin n) → Tables n d × ℕ
  | 0, _ => ((),0)
  | d+1, vs =>
    let l := left vs
    let r := right vs
    let a := route N d l
    let b := route N d r
    let x := panel N l r
    let y := panel N r l
    (⟨a.1,b.1,x.1,y.1⟩, a.2+b.2+x.2+y.2+3*vs.length)

theorem volume_split (N : Input n) (vs : List (Fin n)) (hn : vs.Nodup) :
    volume N vs = volume N (left vs) + volume N (right vs) := by
  unfold volume
  rw [Hier.partition vs, sum_union (shores hn).2.2]

def level (n a m : ℕ) := (a+m)*step n+a*(height n+2)+3*a

theorem route_cost (N : Input n) (d : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) :
    (route N d vs).2 ≤ d * level n vs.length (volume N vs) := by
  induction d generalizing vs with
  | zero => simp [route]
  | succ d ih =>
    obtain ⟨hl,hr,_⟩ := shores hn
    simp only [route]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (ih _ hl) (ih _ hr)) (panel_cost _ _ _ hl))
      (panel_cost _ _ _ hr)) le_rfl).trans_eq ?_
    have he : vs.length = (left vs).length + (right vs).length := by
      rw [← List.length_append, join]
    rw [volume_split N vs hn, he]
    unfold level
    ring

def allowance (N : Input n) := height n * level n n (∑ i, (N i).length)

theorem order_cost (N : Input n) (o : Order (Fin n)) :
    (route N (depth o) o.vertices).2 ≤ allowance N := by
  have he : o.vertices.length = n := by
    rw [← List.toFinset_card_of_nodup o.nodup, o.covers, card_univ, Fintype.card_fin]
  simpa only [volume, o.covers, depth, he, allowance, height] using
    route_cost N (depth o) o.vertices o.nodup

def keys (b : Panel n) : Input n := fun i => (row b i).keys

theorem support_eq (N : Input n) (xs ys : List (Fin n)) :
    Sparse.support (keys (panel N xs ys).1) xs.toFinset ys.toFinset =
      Sparse.support N xs.toFinset ys.toFinset := by
  funext i
  unfold Sparse.support keys
  rw [(panel_spec N xs ys i (List.mem_toFinset.mp i.property)).2]
  simp [inter_assoc]

noncomputable section
open Hier

theorem strip_eq (K : Type) [Field K] (N : Input n) (xs ys : List (Fin n)) :
    Sparse.asStrip K (keys (panel N xs ys).1) xs.toFinset ys.toFinset =
      Sparse.asStrip K N xs.toFinset ys.toFinset := by
  unfold Sparse.asStrip
  rw [support_eq]

def materialize (K : Type) [Field K] (N : Input n) :
    (d : ℕ) → List (Fin n) → Tables n d → Store (Fin n) K d
  | 0, _, _ => Sparse.edge K N
  | d+1, vs, t =>
    let l := left vs
    let r := right vs
    ⟨materialize K N d l t.ll, materialize K N d r t.rr,
     Sparse.asStrip K (keys t.lr) l.toFinset r.toFinset,
     Sparse.asStrip K (keys t.rl) r.toFinset l.toFinset⟩

theorem materialize_eq (K : Type) [Field K] (N : Input n) (d : ℕ) (vs : List (Fin n)) :
    materialize K N d vs (route N d vs).1 = Sparse.buildOver K N d vs := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih =>
    simp only [route, materialize, Sparse.buildOver, ih, strip_eq]
    rfl

end
end DyadicRank.Route
