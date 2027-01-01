import MathProofs.DyadicRank.WordField
import MathProofs.DyadicRank.SieveTree

/-! Canonical residue words for signed sieving. Only the specification
uses integer role products. One modular word per vertex is enough
throughout an entire recursion at a fixed characteristic. -/
namespace DyadicRank.WordSieve
open Bits Sieve Finset
variable {q : ℕ} [Fact q.Prime]

def addCost (b : ℕ) := 2*(b+1)

def subtract (b q x y : ℕ) :=
  let t := times b q y b (q-1)
  let r := plus b q x t.1
  (r.1,t.2+r.2)

theorem subtract_spec (b : ℕ) (hq : q ≤ 2^b) (x y : ZMod q) :
    subtract b q x.val y.val = ((x-y).val,productCost b+addCost b) := by
  unfold subtract
  rw [← neg_one_word (p := q), times_spec b hq]
  simp only [plus_spec b hq,mul_neg_one,sub_eq_add_neg,productCost,addCost]

def collect (b q : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,0)
  | t::ts =>
    let u := collect b q ts
    let z := plus b q t.1 u.1
    (z.1,t.2+u.2+z.2)

theorem collect_extra {I : Type} (b : ℕ) (hq : q ≤ 2^b) (f : I → ZMod q) (c : ℕ)
    (extra : I → ℕ) (g : I → ℕ × ℕ) (hg : ∀ i, g i = ((f i).val,c + extra i)) (xs : List I) :
    collect b q (xs.map g) =
      ((xs.map f).sum.val,xs.length*(c+addCost b) + (xs.map extra).sum) := by
  induction xs with
  | nil => simp [collect]
  | cons i xs ih =>
    simp only [List.map_cons,collect,ih,hg i,plus_spec b hq,List.sum_cons,List.length_cons,
      Nat.succ_mul,addCost]
    congr 1
    omega

theorem collect_spec {I : Type} (b : ℕ) (hq : q ≤ 2^b) (f : I → ZMod q) (c : ℕ)
    (g : I → ℕ × ℕ) (hg : ∀ i, g i = ((f i).val,c)) (xs : List I) :
    collect b q (xs.map g) = ((xs.map f).sum.val,xs.length*(c+addCost b)) := by
  simpa only [List.map_const',List.sum_replicate,smul_zero,Nat.add_zero] using
    collect_extra b hq f c (fun _ => 0) g (fun i => hg i) xs

variable {V : Type} {p : ℕ}

abbrev Row (V : Type) := V → ℕ

def reprRow (q : ℕ) (z : Weight V) : Row V := fun x => (z x : ZMod q).val

def point (b q : ℕ) (w : Fin (p+1) → Row V) (i j : Fin p) (x : V) :=
  times b q (if i = j then w 0 x else 1) b (w j.succ x)

theorem point_spec (b : ℕ) (hq : q ≤ 2^b) (w : Fin (p+1) → Weight V) (i j : Fin p) (x : V) :
    point b q (fun a => reprRow q (w a)) i j x =
      (reprRow q (Sieve.merge w i j) x,productCost b) := by
  have he : (if i = j then ((w 0 x : ℤ) : ZMod q).val else 1) =
      ((if i = j then w 0 x else 1 : ℤ) : ZMod q).val := by
    split
    · rfl
    · exact (by rw [Int.cast_one,ZMod.val_one'' (Fact.out : Nat.Prime q).ne_one])
  simp only [point,reprRow,he,times_spec b hq,Sieve.merge,Int.cast_mul,productCost]

variable [Fintype V]

def combine (b q : ℕ) (w : Fin (p+1) → Row V) (i : Fin p) :=
  let a := point b q w i
  ((fun j x => (a j x).1),∑ j, ∑ x, (a j x).2)

theorem combine_spec (b : ℕ) (hq : q ≤ 2^b) (w : Fin (p+1) → Weight V) (i : Fin p) :
    combine b q (fun a => reprRow q (w a)) i =
      ((fun j => reprRow q (Sieve.merge w i j)),p*(Fintype.card V*productCost b)) := by
  simp only [combine,point_spec b hq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end DyadicRank.WordSieve
