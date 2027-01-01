import MathProofs.DyadicRank.StoredOperandProject

/-! Give each reversed incidence list one indexed starting word.
A read of the start cannot fail for an empty list because the
terminator itself was written at that address. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Batch (bits lt_two_pow)
open Arena (Word narrow)
open MomentPacked (view seed_spec)
open MomentPacked.Cursor (readAt get_eq)
open StoredHead (Points lay lay_spec cells stamp)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n H : ℕ} {a h : Bank}

def reversed (L : Route.Input n) := fun x => (L x).reverse

def count (L : Route.Input n) := cells (reversed L) (List.finRange n)

theorem count_eq (L : Route.Input n) : count L = Arena.entries L+n := by
  rw [count,cells,← List.sum_toFinset _ (List.nodup_finRange n),
    Sieve.Pinned.Discovery.ids]
  simp [StoredHead.line,reversed,Finset.sum_add_distrib,Arena.entries]

def select (f : Fin n → Option (Word H)) (x : Fin n) := (f x).getD (narrow H 0)

theorem select_eq {f : Fin n → Option (Word H)} {x : Fin n} {l : List (Fin n)}
    (hr : Points a (f x) l) : some (select f x) = f x := by
  obtain ⟨k,he,ht⟩ := hr
  have hk : k < 2^H := by
    cases l with
    | nil =>
      change MomentStream.Reads H a k [(none : Option (Fin n))] at ht
      exact (Nat.le_add_right _ _).trans_lt ht.2.1
    | cons y ys =>
      change MomentStream.Reads H a k (some y :: StoredHead.line ys) at ht
      exact (Nat.le_add_right _ _).trans_lt ht.2.1
  simp only [select,he,addr,ite_eq_left hk,Option.getD_some]

def Indexed (H : ℕ) (L : Route.Input n) (a h : Bank) :=
  n*H ≤ h.size ∧
  ∀ x, Points a (some (view 0 n H h x)) (reversed L x)

def install (H : ℕ) (L : Route.Input n) (a h : Bank) :=
  let z := lay (reversed L) (List.finRange n) (addr H 0) a
  let v := MomentPacked.Cursor.fill (bits (n*H)) 0 (select z.2.1) h n
  (z.1,v.1,z.2.2+MomentStream.price (bits (n*H)) v)

theorem install_spec (L : Route.Input n)
    (ha : count L*bits n ≤ a.size) (ht : count L*bits n < 2^H) (hh : n*H ≤ h.size) :
    let z := install H L a h
    Window 0 (count L*bits n) a z.1 ∧ Window 0 (n*H) h z.2.1 ∧
      Indexed H L z.1 z.2.1 ∧ z.2.2 = count L*stamp H n+n*cell n H := by
  let z := lay (reversed L) (List.finRange n) (addr H 0) a
  obtain ⟨hw,hp,hc⟩ := lay_spec (k := 0) (A := H) (d := a) (reversed L) (List.finRange n)
    (by rw [Nat.zero_add]; exact ha) (by rw [Nat.zero_add]; exact ht)
  obtain ⟨hv,he,_⟩ := seed_spec (k := 0) (a := h) (select z.2.1) (by rw [Nat.zero_add]; exact hh)
  have hx := StoredBatch.Packed.copy_eq (k := 0) (n := n) (w := H)
    (A := bits (n*H)) (by change 0+n*H < 2^bits (n*H); rw [Nat.zero_add]; exact lt_two_pow _)
    (select z.2.1) h n le_rfl
  rw [Nat.zero_add] at hw hv
  dsimp only [install]
  rw [hx,hc]
  refine ⟨hw,hv,⟨hh.trans_eq hv.size.symm,?_⟩,?_⟩
  · intro x
    change Points z.1 (some (view 0 n H (MomentPacked.seed 0 (select z.2.1) h).1 x))
      (reversed L x)
    have ht' : Points z.1 (z.2.1 x) (reversed L x) := hp x (List.mem_finRange x)
    rw [he,select_eq (f := z.2.1) (x := x) ht']
    exact ht'
  · simp only [MomentStream.price,cell,StoredBatch.Packed.port,count]
    ring

def head (H : ℕ) (h : Bank) (x : Fin n) :=
  let z := readAt (bits (n*H)) 0 H x h
  (some z.1,MomentStream.price (bits (n*H)) z)

theorem head_spec {L : Route.Input n} (hi : Indexed H L a h) (x : Fin n) :
    Points a (head H h x).1 (L x).reverse ∧ (head H h x).2 = cell n H := by
  have ha : 0+n*H < 2^bits (n*H) := by rw [Nat.zero_add]; exact lt_two_pow _
  simp only [head,get_eq x h ha]
  exact ⟨hi.2 x,rfl⟩

end DyadicRank.StoredOperand
