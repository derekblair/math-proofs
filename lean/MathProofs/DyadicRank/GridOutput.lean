import MathProofs.DyadicRank.GridRam

/-! Read the materialized grid in the order of the contracted blocks.
Each output is accumulated directly into its final rectangular slot.
The slot reader uses the same finite index map as the count arrays. -/
noncomputable section
namespace DyadicRank.Shared.Ram
variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] {q d : ℕ}

def area (I J : Type) [Fintype I] [Fintype J] := Fintype.card I * Fintype.card J

def getRect (I J : Type) [Fintype I] [Fintype J] (z : ℕ) (a : Mem) (i : I) (j : J) :=
  a[z+(Cache.index I J (i,j)).val]?.getD 0

/-- A constraint on the actual natural number in a cell. The unconditional
simulation of a grid still works outside the prime and width hypotheses. -/
def IsResidue (S B q x : ℕ) : Prop :=
  q.Prime → q ≤ 2^B → searchLimit (S+18) ≤ 2^B → x < q

def InRange (ok : ℕ → Prop) (lo hi : ℕ) (a : Mem) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → ok (a[k]?.getD 0)

theorem rect_range {ok : ℕ → Prop} {z : ℕ} {a : Mem}
    (h : ∀ i j, ok (getRect I J z a i j)) :
    InRange ok z (z+area I J) a := by
  intro k hl hh
  have hk : k-z < area I J := by omega
  obtain ⟨⟨i,j⟩,he⟩ := (Cache.index I J).surjective ⟨k-z,hk⟩
  have hv : (Cache.index I J (i,j)).val = k-z := congrArg Fin.val he
  have hr := h i j
  rw [getRect,hv,Nat.add_sub_of_le hl] at hr
  exact hr

def linear (A : I → J → ℕ) (k : ℕ) :=
  if h : k < area I J then
    let p := (Cache.index I J).symm ⟨k,h⟩
    A p.1 p.2
  else 0

def putRect (z : ℕ) (A : Mem → I → J → ℕ) (a : Mem) :=
  emit z (fun b => linear (A b)) a (area I J)

theorem putRect_spec {z : ℕ} {a : Mem} (A : Mem → I → J → ℕ) (X : I → J → ℕ)
    (hc : z+area I J ≤ a.size) (ha : ∀ b, Change z (z+area I J) a b → A b = X) :
    Change z (z+area I J) a (putRect z A a) ∧ getRect I J z (putRect z A a) = X := by
  obtain ⟨e,r⟩ := emit_spec (fun b => linear (A b)) (linear X) _ hc
    (fun b hb i _ => congrArg (fun Y => linear Y i) (ha b hb))
  refine ⟨e,?_⟩
  funext i j
  have hi : (Cache.index I J (i,j)).val < area I J := (Cache.index I J (i,j)).isLt
  rw [getRect,putRect,r _ hi,Option.getD_some,linear,dite_eq_left hi]
  exact congrArg (fun p : I × J => X p.1 p.2) ((Cache.index I J).symm_apply_apply (i,j))

def residues (I J : Type) [Fintype I] [Fintype J] (q z : ℕ) : Input I J q :=
  fun a i j => (getRect I J z a i j : ZMod q)

theorem residues_ready {x z : ℕ} (hx : x+area I J ≤ z) : Ready z (residues I J q x) := by
  intro a b h e
  funext i j
  have hi : (Cache.index I J (i,j)).val < area I J := (Cache.index I J (i,j)).isLt
  simp only [residues,getRect,e.same (x+(Cache.index I J (i,j)).val) (by omega)]

def accumulate (I D J : Type) [Fintype I] [Fintype D] [Fintype J]
    (B q z : ℕ) (hd : 0 < d) (a : Mem) (i : I) (j : J) :=
  let x := MomentGrid.slot hd i
  let y := MomentGrid.slot hd j
  (WordSieve.collect B q (List.ofFn fun k : Blocks D d =>
    (readTiles I D J d z a x.1 k y.1 x.2 y.2,0))).1

def execute (K : Driver) (B t out z : ℕ) (hd : 0 < d) (A : Input I D q) (C : Input D J q)
    (a : Mem) :=
  let u := grid K B t z hd A C a
  (putRect out (accumulate I D J B q z hd) u.1,u.2)

theorem execute_spec (S B t out z : ℕ) (hd : 0 < d) (A : Input I D q) (C : Input D J q)
    (a : Mem) (ha : Ready z A) (hc : Ready z C) (ho : out+area I J ≤ z)
    (hs : tileTop z d (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d) ≤ a.size) :
    let u := execute (driver S B q t) B t out z hd A C a
    let top := tileTop z d (jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d)
    (∃ b, Change z top a b ∧ Change out (out+area I J) b u.1) ∧
      (d ≤ S → InRange (IsResidue S B q) out (out+area I J) u.1) ∧
      (residues I J q out u.1,u.2) = blocked (prepare S B q t) B t d (A a) (C a) := by
  let v := grid (driver S B q t) B t z hd A C a
  let n := jobs (Fintype.card I) (Fintype.card D) (Fintype.card J) d
  obtain ⟨ev,rv⟩ := grid_spec S B t z hd A C a ha hc hs
  have hout : out+area I J ≤ v.1.size := by
    have hz : z ≤ tileTop z d n := (slot_ge d z (n+2)).trans (Nat.le_add_right _ _)
    rw [ev.size]
    exact ho.trans (hz.trans hs)
  have he : ∀ b, Change out (out+area I J) v.1 b →
      accumulate I D J B q z hd b = accumulate I D J B q z hd v.1 := by
    intro b eb
    funext i j
    simp only [accumulate,tiles_stable (I := I) (D := D) (J := J) (d := d) eb ho]
  obtain ⟨ew,r⟩ := putRect_spec (accumulate I D J B q z hd) _ hout he
  rw [tiles_eq] at rv
  obtain ⟨ht,hw⟩ := Prod.mk.inj rv
  have raw (i : I) (j : J) :
      getRect I J out (putRect out (accumulate I D J B q z hd) v.1) i j =
        (MomentGrid.laneSum S B hd (A a) (C a) i j).1 := by
    rw [r]
    simp only [accumulate,v,ht,MomentGrid.laneSum]
  refine ⟨⟨v.1,ev,ew⟩,?_,?_⟩
  · intro hn
    refine rect_range (I := I) (J := J) (ok := IsResidue S B q) (z := out)
      (a := putRect out (accumulate I D J B q z hd) v.1) ?_
    intro i j hp hq hl
    let : Fact q.Prime := ⟨hp⟩
    change getRect I J out (putRect out (accumulate I D J B q z hd) v.1) i j < q
    rw [raw,MomentGrid.laneSum_spec hq hl hd hn]
    exact ZMod.val_lt _
  rw [blocked_eq]
  apply Prod.ext
  · funext i j
    change (getRect I J out (putRect out (accumulate I D J B q z hd) v.1) i j : ZMod q) =
      MomentGrid.product S B d (A a) (C a) i j
    rw [raw,MomentGrid.product,dite_eq_left hd]
  · exact hw

end DyadicRank.Shared.Ram
