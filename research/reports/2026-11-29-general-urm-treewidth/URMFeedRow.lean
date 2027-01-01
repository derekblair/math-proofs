import URMFeedTag
import URMTableTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Memory.Frame (marks)
open Sequential.HeadTape (Cursor draw draw_spec)
open Sequential.Serial.Ribbon (split_draw)
open Sequential.Serial.Ribbon.Spindle (turn turn_eq)
open KeyBits
open Routing hiding route

/-- The full payload is present, so the two prefix draws are
insensitive to an arbitrary following table and its tail. -/
theorem row_ports (b n m : ℕ) (x : Bus (rowWidth b n m)) (xs : List Bool) :
    let p := (Canon.layout b n m).parse x
    let h : Cursor := ⟨[],List.ofFn x ++ xs⟩
    List.ofFn (draw b h).1 = maskBits p.1 ∧
      List.ofFn (draw b (draw b h).2).1 = maskBits p.2.1 := by
  intro p h
  let a := spanBits 1 b
  let d := bodyWidth b n m
  have size : a = b := by simp only [a,spanBits_eq,mul_one]
  have one : List.ofFn (draw b h).1 = List.ofFn (draw a h).1 := by rw [size]
  have two : List.ofFn (draw b (draw b h).2).1 =
      List.ofFn (draw a (draw a h).2).1 := by rw [size]
  have all : (draw (a+(a+d)) h).1 = x := by
    change (draw (rowWidth b n m) ⟨[],List.ofFn x ++ xs⟩).1 = x
    rw [(draw_spec _ _).1] <;> simp only [Sequential.pull_spec] <;> rfl
  have left : front a (a+d) x = (draw a h).1 := by
    have e := congrArg (front a (a+d)) all
    rw [split_draw a (a+d) h,front_concat] at e
    exact e.symm
  have right : front a d (back a (a+d) x) = (draw a (draw a h).2).1 := by
    have e := congrArg (back a (a+d)) all
    rw [split_draw a (a+d) h,back_concat] at e
    rw [← e,split_draw a d,front_concat]
  change _ = maskBits (((raw 1).vector b).parse (front a (a+d) x)) ∧
    _ = maskBits (((raw 1).vector b).parse (front a d (back a (a+d) x)))
  rw [one,two,mask_parse,mask_parse,left,right] <;> exact ⟨rfl,rfl⟩

/-- Leave the tagged row in its original place. The tag stack is
parked during the two field reads and the payload rewind. -/
def route (t s : Head) : Staged :=
  let h := header s
  let r := stage t h.1.source
  let a := Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.transfer h.1.kept r.source
  {r with source := a.dst, work := h.2+r.work+a.work}

variable {b : ℕ}

def marked (u : State b) (xs f : List Bool) : Head :=
  ⟨true::(encodeKey u ++ xs),f⟩

theorem marked_eq (u : State b) (xs f : List Bool) :
    let z := (rowField b u.1 u.2.1).bits u.2.2
    marked u xs f = ⟨headBits (u.1+1) u.2.1 ++ (List.ofFn z ++ xs),f⟩ := by
  have push (i : ℕ) (p : List Bool) : tag i p ++ xs = tag i (p ++ xs) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [tag,List.cons_append,ih,tag]
  simp only [marked,encodeKey,headBits,List.append_assoc]
  rw [push,push,append_tag,append_tag] <;> rfl

def rowPins (u : State b) :=
  (Canon.layout b u.1 u.2.1).parse ((rowField b u.1 u.2.1).bits u.2.2)

theorem route_spec (u : State b) (xs f : List Bool) (t : Head) (ht : t.live = marks b) :
    let s := marked u xs f
    let r := route t s
    r.timer = timer b ∧ r.active = ⟨maskBits (rowPins u).1,[]⟩ ∧
      r.used = ⟨maskBits (rowPins u).2.1,[]⟩ ∧ r.source.live = s.live ∧
      r.work ≤ 44*b+6+11*(u.1+u.2.1+3) := by
  let z := (rowField b u.1 u.2.1).bits u.2.2
  let w := (headBits (u.1+1) u.2.1).reverse
  let x : Head := ⟨List.ofFn z ++ xs,w ++ f⟩
  let d : Head := ⟨w,[]⟩
  have head : header (marked u xs f) =
      (⟨.done,x,d⟩,6*(u.1+1+u.2.1+2)) := by
    rw [marked_eq]
    exact header_eq _ _ _ _
  obtain ⟨clock,a,c,src,cost⟩ := stage_spec t x ht
  obtain ⟨left,right⟩ := row_ports b u.1 u.2.1 z xs
  obtain ⟨_,back,fee,_,_⟩ := turn_eq d (stage t x).source
  simp only [route,head,Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.transfer_eq]
  refine ⟨clock,a.trans (congrArg (fun ys => Head.mk ys []) left),
    c.trans (congrArg (fun ys => Head.mk ys []) right),back.trans ?_,?_⟩
  · rw [src,marked_eq]
    simp only [x,d,w,List.reverse_reverse,z]
  · have len : d.live.length = u.1+u.2.1+3 := by
      simp only [d,w,List.length_reverse,headBits,List.length_append,tag_length,List.length_nil]
      omega
    rw [fee,len]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.row_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.marked_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.route_spec
