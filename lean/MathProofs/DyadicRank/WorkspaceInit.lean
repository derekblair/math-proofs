import MathProofs.DyadicRank.CountCursor
import MathProofs.DyadicRank.SquareMemory

/-! Initialize the reserved array once. A single address register
tracks the next push. The size read, all increments, comparisons
and branches, and the final unsuccessful test are charged. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena
open Shared.Ram (Mem)
variable {α : ℕ}

structure FillState (α : ℕ) where
  data : Mem
  pos : Word α
  cost : ℕ

def fillRate (B α : ℕ) := transfer α B + α + α + 1

def fillFee (B α z : ℕ) := transfer α α + z*fillRate B α + (α+1)

def fillStart (z : Word α) : FillState α :=
  ⟨Array.emptyWithCapacity z.val,narrow α 0,transfer α α⟩

def fillNext (B test : ℕ) (t : FillState α) : FillState α :=
  let u := advance α t.pos.val 1
  ⟨t.data.push 0,u.1,t.cost+(transfer α B+test+u.2+1)⟩

def fillLoop (B : ℕ) (z : Word α) : ℕ → FillState α → FillState α
  | 0, t => t
  | fuel+1, t =>
    let c := before t.pos z
    if c.1 then fillLoop B z fuel (fillNext B c.2 t)
    else ⟨t.data,t.pos,t.cost+(c.2+1)⟩

private theorem fill_more (B : ℕ) (z : Word α) (j : ℕ) (t : FillState α)
    (h : t.pos.val < z.val) :
    fillLoop B z (j+1) t = fillLoop B z j (fillNext B α t) := by
  simp only [fillLoop,before_spec,decide_eq_true_eq,ite_eq_left h]

/-- Stop after any number of successful tests, including just before
the terminal test. The cursor and the array size advance together. -/
theorem fillLoop_prefix (B : ℕ) (z : Word α) (j : ℕ) (t : FillState α)
    (hj : t.pos.val+j ≤ z.val) :
    let v := fillLoop B z j t
    v.data.toList = t.data.toList ++ List.replicate j 0 ∧
      v.pos.val = t.pos.val+j ∧ v.cost = t.cost+j*fillRate B α := by
  induction j generalizing t with
  | zero => simp [fillLoop]
  | succ j ih =>
    have h : t.pos.val < z.val := by omega
    have ha := advance_spec (L := α) (x := t.pos.val) (y := 1) (by have := z.isLt; omega)
    have hu : (fillNext B α t).pos.val = t.pos.val+1 := ha.2
    have he : (fillNext B α t).cost = t.cost+fillRate B α := by
      simp only [fillNext,ha.1,fillRate]
    obtain ⟨hd,hp,hc⟩ := ih (fillNext B α t) (by rw [hu]; omega)
    rw [fill_more B z j t h]
    refine ⟨hd.trans ?_,hp.trans ?_,hc.trans ?_⟩
    · simp [fillNext,List.replicate_succ]
    · rw [hu]
      omega
    · rw [he,Nat.succ_mul]
      omega

theorem fill_addresses (B : ℕ) (z : Word α) (j : ℕ) (hj : j < z.val) :
    let v := fillLoop B z j (fillStart z)
    v.data.size = j ∧ v.pos.val = j ∧ v.data.size < z.val ∧ v.pos.val < 2^α := by
  have hz : (fillStart z).pos.val = 0 := narrow_ok α 0 (by positivity)
  obtain ⟨hd,hp,_⟩ := fillLoop_prefix B z j (fillStart z) (by rw [hz,zero_add]; exact hj.le)
  have hs : (fillLoop B z j (fillStart z)).data.size = j := by
    simpa [fillStart] using congrArg List.length hd
  rw [hz,zero_add] at hp
  exact ⟨hs,hp,hs.trans_lt hj,hp.trans_lt (hj.trans z.isLt)⟩

def seedWorkspace (B : ℕ) (z : Word α) :=
  let t := fillLoop B z (z.val+1) (fillStart z)
  (t.data,t.cost)

private theorem fillLoop_last (B : ℕ) (z : Word α) (j : ℕ) (t : FillState α)
    (hj : t.pos.val+j = z.val) :
    let v := fillLoop B z j t
    fillLoop B z (j+1) t = ⟨v.data,v.pos,v.cost+(α+1)⟩ := by
  induction j generalizing t with
  | zero =>
    have h : ¬t.pos.val < z.val := by omega
    simp only [fillLoop,before_spec,decide_eq_true_eq,ite_eq_right h]
  | succ j ih =>
    have h : t.pos.val < z.val := by omega
    have hv := (advance_spec (L := α) (x := t.pos.val) (y := 1)
      (by have := z.isLt; omega)).2
    have hu : (fillNext B α t).pos.val = t.pos.val+1 := hv
    rw [fill_more B z (j+1) t h,fill_more B z j t h]
    exact ih (fillNext B α t) (by rw [hu]; omega)

theorem seedWorkspace_spec (B : ℕ) (z : Word α) :
    (seedWorkspace B z).1.size = z.val ∧
      (seedWorkspace B z).1.toList = List.replicate z.val 0 ∧
      (seedWorkspace B z).2 = fillFee B α z.val := by
  have hz : (fillStart z).pos.val = 0 := narrow_ok α 0 (by positivity)
  have he : (fillStart z).pos.val+z.val = z.val := by rw [hz,zero_add]
  obtain ⟨hd,_,hc⟩ := fillLoop_prefix B z z.val (fillStart z) he.le
  rw [seedWorkspace,fillLoop_last B z z.val (fillStart z) he]
  dsimp only
  refine ⟨?_,?_,congrArg (· + (α+1)) hc⟩
  · simpa [fillStart] using congrArg List.length hd
  · simpa [fillStart] using hd

end DyadicRank.Cache.Slots.Deferred.Direct
