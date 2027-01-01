import MathProofs.DyadicRank.StoredLookupSearch

/-! Read just the available heads. Equal heads come from the left
run first. The two source intervals may overlap each other. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)
open Arena (Word narrow)
open Lookup (Packed)

structure Segment (w src dst stop : ℕ) (z : Bank) (xs : List ℕ) : Prop where
  loaded : Packed src w z xs
  apart : src + w*xs.length ≤ dst ∨ stop ≤ src

variable {w src mid dst stop x : ℕ} {z : Bank} {xs ys : List ℕ}

theorem Segment.first (h : Segment w src dst stop z (x :: xs)) :
    (fetch w src z).1.val = x := by
  simpa only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] using h.loaded 0 (by simp)

theorem Segment.rest (h : Segment w src dst stop z (x :: xs)) :
    Segment w (src+w) dst stop z xs := by
  refine ⟨?_,?_⟩
  · intro i hi
    have hh := h.loaded (i+1) (by simpa using hi)
    rw [List.getElem_cons_succ,Nat.mul_succ,
      show src + (w*i+w) = src+w+w*i by omega] at hh
    exact hh
  · have ha := h.apart
    rw [List.length_cons,Nat.mul_succ] at ha
    omega

structure Choice (w : ℕ) where
  head : Word w
  probes : ℕ
  left : ℕ
  right : ℕ
  a : ℕ
  b : ℕ

def choose (w src mid : ℕ) (z : Bank) : ℕ → ℕ → Choice w
  | 0, 0 => ⟨narrow w 0,0,src,mid,0,0⟩
  | a+1, 0 =>
    let u := fetch w src z
    ⟨u.1,u.2,src+w,mid,a,0⟩
  | 0, b+1 =>
    let v := fetch w mid z
    ⟨v.1,v.2,src,mid+w,0,b⟩
  | a+1, b+1 =>
    let u := fetch w src z
    let v := fetch w mid z
    if u.1.val ≤ v.1.val then ⟨u.1,u.2+v.2,src+w,mid,a,b+1⟩
    else ⟨v.1,u.2+v.2,src,mid+w,a+1,b⟩

theorem choose_spec (hx : Segment w src dst stop z xs) (hy : Segment w mid dst stop z ys)
    (hn : 0 < xs.length + ys.length) :
    let h := choose w src mid z xs.length ys.length
    ∃ l r : List ℕ, Segment w h.left dst stop z l ∧ Segment w h.right dst stop z r ∧
      h.a = l.length ∧ h.b = r.length ∧ h.probes ≤ 2*w ∧
      xs.merge ys (fun x y => x ≤ y) = h.head.val :: l.merge r (fun x y => x ≤ y) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      refine ⟨[],ys,hx,hy.rest,rfl,rfl,?_,?_⟩
      · simp only [List.length_nil,List.length_cons,choose,fetch_probes]
        omega
      · simp only [List.length_nil,List.length_cons,choose,hy.first,List.nil_merge]
  | cons x xs =>
    cases ys with
    | nil =>
      refine ⟨xs,[],hx.rest,hy,rfl,rfl,?_,?_⟩
      · simp only [List.length_nil,List.length_cons,choose,fetch_probes]
        omega
      · simp only [List.length_nil,List.length_cons,choose,hx.first,List.merge_right]
    | cons y ys =>
      by_cases he : x ≤ y
      · simp only [List.length_cons,choose,hx.first,hy.first,he,ite_true,fetch_probes,
          List.cons_merge_cons,decide_eq_true_eq]
        exact ⟨xs,y :: ys,hx.rest,hy,rfl,rfl,by omega,rfl⟩
      · simp only [List.length_cons,choose,hx.first,hy.first,he,ite_false,fetch_probes,
          List.cons_merge_cons,decide_eq_true_eq]
        exact ⟨x :: xs,ys,hx,hy.rest,rfl,rfl,by omega,rfl⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
