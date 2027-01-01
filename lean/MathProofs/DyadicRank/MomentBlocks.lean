import MathProofs.DyadicRank.MomentGrid
import MathProofs.DyadicRank.LeafTally

/-! Reconstruct each strip separately on small cuts. On large cuts
block the two weighted moments along their respective shore axes. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier

variable {V K : Type}

/-- Use only the lengths present in this direction at this split. -/
def span : Rect V K → ℕ
  | [] => 1
  | a :: as => max a.length (span as)

theorem span_le (a : Rect V K) {R : ℕ} :
    span a ≤ R ↔ 1 ≤ R ∧ ∀ w ∈ a, w.length ≤ R := by
  induction a with
  | nil => simp [span]
  | cons w a ih =>
    rw [span,max_le_iff,ih]
    constructor
    · rintro ⟨hw,hr,ha⟩
      refine ⟨hr,fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl|h
      · exact hw
      · exact ha z h
    · rintro ⟨hr,ha⟩
      exact ⟨ha w List.mem_cons_self,hr,fun z hz => ha z (List.mem_cons_of_mem _ hz)⟩

theorem span_spec (a : Rect V K) :
    1 ≤ span a ∧ ∀ w ∈ a, w.length ≤ span a := (span_le a).mp le_rfl

-- The schedules and their costs make sense for every modulus. Only the
-- value identities use the prime-field correctness of the square product.
variable {n B q d : ℕ}

def strip (n B d : ℕ) (s t : Finset V) (w : Strip V (ZMod q)) (x : s) (y : t) :=
  product n B d (fun (i : s) (k : Fin w.length) => (w.get k).1 i)
    (fun k (j : t) => (w.get k).2 j) x y

theorem strip_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : 0 < d) (hn : d ≤ n) (s t : Finset V) (w : Strip V (ZMod q)) (x : s) (y : t) :
    strip n B d s t w x y = entry w x y := by
  rw [strip,product_ok hq hl hd hn,← Fin.sum_ofFn]
  symm
  simpa only [entry,List.ofFn_get,Function.comp_def] using
    congrArg List.sum (List.map_ofFn (f := w.get) (g := fun p => p.1 x * p.2 y))

def reconstruct (n B d : ℕ) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) :=
  ∑ x : s, ∑ y : t, u x * v y * (a.map fun w => strip n B d s t w x y).prod

theorem reconstruct_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : 0 < d) (hn : d ≤ n) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) :
    reconstruct n B d s t u v a = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
  simp only [reconstruct,strip_ok hq hl hd hn,point]
  refine Eq.trans ?_ (Finset.sum_attach s (fun x => ∑ y ∈ t, u x * v y * point a x y))
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_attach t (fun y => u x.val * v y * point a x.val y)

def table {I J : Type} [Fintype I] [Fintype J] (n B d : ℕ)
    (s : Finset V) (u : V → ZMod q) (F : V → I → ZMod q) (G : V → J → ZMod q) :=
  product n B d (fun i (x : s) => u x * F x i) (fun (x : s) j => G x j)

theorem table_ok [Fact q.Prime] {I J : Type} [Fintype I] [Fintype J]
    (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B) (hd : 0 < d) (hn : d ≤ n)
    (s : Finset V) (u : V → ZMod q) (F : V → I → ZMod q) (G : V → J → ZMod q)
    (i : I) (j : J) : table n B d s u F G i j = moment s u F G i j := by
  rw [table,product_ok hq hl hd hn,moment]
  exact Finset.sum_attach s (fun x => u x * F x i * G x j)

def grouped (n B d : ℕ) (s t : Finset V) (u v : V → ZMod q) (a c : Rect V (ZMod q)) :=
  ∑ i, ∑ j, table n B d s u (first a) (first c) i j * table n B d t v (second a) (second c) i j

theorem grouped_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : 0 < d) (hn : d ≤ n) (s t : Finset V) (u v : V → ZMod q) (a c : Rect V (ZMod q)) :
    grouped n B d s t u v a c = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point (a ++ c) x y := by
  simp only [grouped,table_ok hq hl hd hn,← pair_eq,pair]

def stripFee (B d x y : ℕ) (a : Rect V K) :=
  (a.map fun w => columns B d x w.length y).sum +
    ((a.length+3)*(x+y)*(x+y))*opColumns B

def pairFee (B d x y : ℕ) (a c : Rect V K) :=
  let X := Fintype.card (Index a)
  let Y := Fintype.card (Index c)
  columns B d X x Y + columns B d X y Y +
    ((a.length+c.length+1)*(x+y)*(X+Y) + 2*X*Y)*opColumns B

def cross (n B : ℕ) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) :=
  let S := s.card+t.card
  let R := span a
  let k := a.length/2
  if a.length < 2 then
    let z := blockT 1 u v a s t
    (z.val,z.ops*opColumns B)
  else if S ≤ 1 then (0,0)
  else if S < R^k then
    let d := min S R
    (reconstruct n B d s t u v a,stripFee B d s.card t.card a)
  else
    (grouped n B (R^k) s t u v (a.take k) (a.drop k),
      pairFee B (R^k) s.card t.card (a.take k) (a.drop k))

theorem cross_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) (hs : s.card+t.card ≤ n) :
    (cross n B s t u v a).1 = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
  have hr : 0 < span a := (span_spec a).1
  dsimp only [cross]
  split
  · exact blockT_val 1 u v a s t
  split
  next h =>
    have he : s.card = 0 ∨ t.card = 0 := by omega
    rcases he with e|e <;> rw [Finset.card_eq_zero.mp e] <;> simp
  next h =>
    split
    · exact reconstruct_ok hq hl (lt_min (by omega) hr) ((min_le_left _ _).trans hs) s t u v a
    next hc =>
      simp only [grouped_ok hq hl (pow_pos hr _) ((le_of_not_gt hc).trans hs),
        List.take_append_drop]

end DyadicRank.MomentGrid
