import URMPostorderGraphPendingCost
import URMPostorderGraphPendingFuel

/-!
Growth of the pending writer's fields and directories. Use only the
fuel and data lengths, without assuming that the input directory is a
correct slot assignment. This permits local bounds at every job.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pending.Growth
open Trial (Word)
open Write (Fields)
open Directory (Book allocate edits)
open Fuel (edit)
open URMSeparator

private def length : Allot.State → Nat
  | .ask _ _ o _ | .copy _ _ o _ | .seek _ _ o _ | .emit _ _ o _ _
  | .reset _ _ o _ _ | .clean _ o _ | .done o => o.length

private def out : Occupy.State → Nat
  | .run a => length a
  | _ => 0

private theorem gain (s z : Occupy.State) (e : Occupy.step s = some z) :
    out z ≤ out s+1 := by
  have growth (u v : Allot.State) (g : Allot.step u = some v) : length v ≤ length u+1 := by
    unfold Allot.step at g
    split at g <;> cases g <;> simp only [length,List.length_cons] <;> omega
  unfold Occupy.step at e
  split at e
  all_goals first
    | (obtain ⟨v,g,rfl⟩ := Option.map_eq_some_iff.mp e; exact growth _ _ g)
    | (cases e <;> exact Nat.zero_le _)

private theorem limit {α : Type} (f : α → Option α) (v : α → Nat) (b : Nat)
    (h : ∀ s z, f s = some z → v z ≤ v s+b) (n : Nat) (x : α) :
    v (Slice.eval f n x) ≤ v x+n*b := by
  induction n generalizing x with
  | zero => simp [Slice.eval]
  | succ n ih =>
    rw [Slice.eval]
    cases e : f x with
    | none => exact Nat.le_add_right _ _
    | some z =>
      have := h x z e
      rw [Nat.succ_mul]
      exact Nat.le_trans (ih z) (by omega)

theorem book (d : Book) (t : Nat) (j : List Nat) :
    (allocate t d j).keys.length ≤ j.length ∧
    (allocate t d j).rev.length ≤ Occupy.time j.length t := by
  have le := limit Occupy.step out 1 gain (Occupy.time j.length t)
    (.seed (Directory.requests d j) (t+1) [])
  simp only [allocate]
  split
  · rename_i u h
    rw [h] at le
    simp only [out,length,Nat.zero_add,Nat.mul_one] at le
    exact ⟨Nat.le_refl _,le⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem changeSize (d : Book) (t : Nat) (b : Bool) (a : List Nat) (f : Fields) :
    (edits t b d a f).size ≤ f.size+2*edit d.keys.length t := by
  have g (s z : Edits.State) (e : Edits.step s = some z) :
      z.data.size ≤ s.data.size+2 := by
    simp only [Edits.step,Edits.seed] at e
    split at e <;> repeat' split at e
    all_goals first | contradiction | (cases e; simp only [Fields.size,List.length_cons]; omega)
  rw [Nat.mul_comm]
  exact limit Edits.step (fun x => x.data.size) 2 g (edit d.keys.length t)
    ⟨.turn,b,d.rev,[],d.keys.map (fun x => decide (x ∉ a)),f⟩

private theorem splitLength (w : Word) : (Tape.split w).1+(Tape.split w).2.length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih => cases b <;> simp only [Tape.split,List.length_cons] <;> omega

theorem get (d : Book) (x : Nat) : (Directory.get x d).length ≤ d.rev.length+1 := by
  have find (ys : List Nat) (w : Word) : (Directory.find x ys w).length ≤ w.length+1 := by
    induction ys generalizing w with
    | nil => simp [Directory.find]
    | cons y ys ih =>
      have h := splitLength w
      have le := ih (Tape.split w).2
      simp only [Directory.find]
      split
      · simp only [Packet.unary,List.length_append,List.length_replicate,List.length_singleton]
        omega
      exact Nat.le_trans le (by omega)
  simpa only [Directory.get,List.length_reverse] using find d.keys d.rev.reverse

theorem entry (d : Book) (t : Nat) (a : Option (List Nat)) (f : Fields) :
    (enter t d a f).size ≤ f.size+2*Fuel.entry t d a := by
  cases a with
  | none => exact Nat.le_refl _
  | some xs => exact changeSize d t false xs f

theorem single (t x y : Nat) (d : Book) (f : Fields) :
    (Fringe.single t x y d f).size ≤ f.size+2*Fuel.localCost t d (.leaf x y)+4 := by
  let j := Shape.distinct [x,y]
  let s := allocate t d j
  let g := edits t true s d.keys f
  let h := Directory.arc x y s g
  have a : g.size ≤ f.size+2*edit s.keys.length t := changeSize _ _ _ _ _
  have c : s.rev.length ≤ Occupy.time j.length t := (book d t j).2
  have b : h.size ≤ g.size+2*s.rev.length+3 := by
    have := get s x
    have := get s y
    simp only [h,Directory.arc,Fields.size,List.length_cons,List.length_append]
    omega
  have e := changeSize s t false [] h
  have k (z : Fields) : (Edits.pair false z).size = z.size+1 := by
    simp only [Edits.pair,Fields.size,List.length_cons]; omega
  change (Edits.pair false (edits t false s [] h)).size ≤
    f.size+2*(Occupy.time j.length t+2*edit s.keys.length t)+4
  rw [k]
  omega

end URMBitRun.Graph.Pending.Growth

#print axioms URMBitRun.Graph.Pending.Growth.book
#print axioms URMBitRun.Graph.Pending.Growth.changeSize
#print axioms URMBitRun.Graph.Pending.Growth.get
#print axioms URMBitRun.Graph.Pending.Growth.entry
#print axioms URMBitRun.Graph.Pending.Growth.single
