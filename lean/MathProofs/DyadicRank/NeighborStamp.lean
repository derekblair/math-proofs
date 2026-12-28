import MathProofs.DyadicRank.NeighborCursor

/-! The first encounter from the right is the last occurrence in
the input. The stamp table persists across all rows. A vertex ID
is its own stamp and the one extra value is used at initialization. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (Word)
open Cache.Slots.Deferred (advance advance_spec)
open Packed (headWidth)
open Route (Input)
variable {n : ℕ}

/-- Reference order only. -/
def keep : List (Fin n) → List (Fin n)
  | [] => []
  | y::ys => if y ∈ ys then keep ys else y :: keep ys

theorem keep_pack (ok : Fin n → Bool) (ho : ∀ y, ok y = true) (ys : List (Fin n)) :
    (Route.pack ok ys).keys = keep ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    let r := Route.pack ok ys
    have he : (Route.fetch r.seen y).1.isSome = true ↔ y ∈ ys := by
      change Route.member r y = true ↔ _
      rw [(Route.pack_spec ok ys).1.2,(Route.pack_spec ok ys).2,ho,and_true]
    change (Route.insertKey y (ok y) r).keys = _
    change r.keys = keep ys at ih
    by_cases h : y ∈ ys
    · simp [Route.insertKey,ho,he.mpr h,keep,h,ih]
    · have hf : (Route.fetch r.seen y).1.isSome = false := by
        simpa using mt he.mp h
      simp [Route.insertKey,ho,hf,keep,h,ih]

theorem keys_keep (N : Input n) (x : Fin n) :
    keys (prepare N).1 x = keep (N x) := by
  simp only [keys,prepare,Route.panel,Route.row_fill _ _ _ x (List.mem_finRange x)]
  exact keep_pack _ (fun y => (Route.mask_mem _ y).mpr (List.mem_finRange y)) _

abbrev Marks (n : ℕ) := Array (Fin (n+1))

def tag (x : Fin n) : Fin (n+1) := ⟨x.val,Nat.lt_succ_of_lt x.isLt⟩
def mark (a : Marks n) (y : Fin n) := a[y.val]?.getD (Fin.last n)
def Fresh (a : Marks n) (x : Fin n) : Prop := ∀ y, mark a y ≠ tag x

theorem fresh_start (x : Fin n) : Fresh (Array.replicate n (Fin.last n)) x := by
  intro y h
  have he := congrArg Fin.val h
  simp [mark,Array.getElem?_replicate,y.isLt,tag] at he
  exact x.isLt.ne he.symm

theorem mark_set {a : Marks n} (ha : a.size = n) (y z x : Fin n) :
    mark (a.setIfInBounds y.val (tag x)) z = if z = y then tag x else mark a z := by
  have hy : y.val < a.size := by rw [ha]; exact y.isLt
  by_cases h : z = y
  · subst z
    simp [mark,Array.getElem?_setIfInBounds,hy]
  · have ne : z.val ≠ y.val := fun e => h (Fin.ext e)
    simp [mark,Array.getElem?_setIfInBounds,hy,h,ne,Ne.symm ne]

structure Buffer (n : ℕ) where
  marks : Marks n
  data : Array (Fin n)
  pos : Word (headWidth n)

def takeKey (x y : Fin n) (a : Buffer n) : Buffer n :=
  if mark a.marks y = tag x then a else
    ⟨a.marks.setIfInBounds y.val (tag x),a.data.push y,(advance (headWidth n) a.pos.val 1).1⟩

structure Written (x : Fin n) (ys : List (Fin n)) (a b : Buffer n) : Prop where
  size : b.marks.size = n
  stamps : ∀ y, mark b.marks y = if y ∈ ys then tag x else mark a.marks y
  order : b.data.toList = a.data.toList ++ (keep ys).reverse
  endPos : b.pos.val = a.pos.val + (keep ys).length

theorem Written.fresh {x z : Fin n} {ys : List (Fin n)} {a b : Buffer n}
    (h : Written x ys a b) (hne : z ≠ x) (hf : Fresh a.marks z) : Fresh b.marks z := by
  intro y
  rw [h.stamps]
  split
  · intro e
    exact hne (Fin.ext (congrArg Fin.val e.symm))
  · exact hf y

theorem take_spec (x : Fin n) (ys : List (Fin n)) (a : Buffer n)
    (ha : a.marks.size = n) (hf : Fresh a.marks x)
    (hp : a.pos.val+(keep ys).length < 2^headWidth n) :
    Written x ys a (ys.foldr (takeKey x) a) := by
  induction ys with
  | nil => exact ⟨ha,by simp,by simp [keep],rfl⟩
  | cons y ys ih =>
    let b := ys.foldr (takeKey x) a
    by_cases hy : y ∈ ys
    · rw [keep,ite_eq_left hy] at hp
      have hb : Written x ys a b := ih hp
      have eq : mark b.marks y = tag x := by rw [hb.stamps,ite_eq_left hy]
      change Written x (y::ys) a (takeKey x y b)
      rw [takeKey,ite_eq_left eq]
      refine ⟨hb.size,?_,?_,?_⟩
      · intro z
        by_cases hz : z = y
        · subst z
          simp [eq]
        · simp [hb.stamps,hz]
      · rw [keep,ite_eq_left hy,hb.order]
      · rw [keep,ite_eq_left hy,hb.endPos]
    · rw [keep,ite_eq_right hy,List.length_cons,← add_assoc] at hp
      have hb : Written x ys a b := ih (by omega)
      have eq : mark b.marks y ≠ tag x := by rw [hb.stamps,ite_eq_right hy]; exact hf y
      have hi : b.pos.val+1 < 2^headWidth n := by rw [hb.endPos]; exact hp
      change Written x (y::ys) a (takeKey x y b)
      rw [takeKey,ite_eq_right eq]
      refine ⟨by simp [hb.size],?_,?_,?_⟩
      · intro z
        simp only [mark_set hb.size,hb.stamps,List.mem_cons]
        by_cases hz : z = y <;> simp [hz]
      · simp [keep,hy,hb.order]
      · change (advance (headWidth n) b.pos.val 1).1.val = _
        rw [(advance_spec hi).2,hb.endPos,keep,ite_eq_right hy,List.length_cons,add_assoc]

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
