import URMSpindleForkFan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)

structure Forked where
  kept : Head
  made : Head
  left : Head
  right : Head
  work : ℕ

def forkSize (v : Forked) := cells v.kept+cells v.made+cells v.left+cells v.right

/-- An empty destination and two empty scratch heads may all
have been used before. The source serves as its own destination. -/
def forkHeads (f : Bool → Bool → Bool) (s : Head) (g l r : List Bool) : Forked :=
  let x := fan f s ⟨[],l⟩ ⟨[],r⟩
  let a := turn x.left x.src
  let b := turn x.right ⟨[],g⟩
  ⟨a.dst,b.dst,a.src,b.src,x.work+a.work+b.work⟩

theorem forkHeads_spec (f : Bool → Bool → Bool) (s : Head) (g l r : List Bool) :
    let z := forkHeads f s g l r
    z.kept = s ∧ z.made.live = image f s.live ∧ z.left.live = [] ∧ z.right.live = [] ∧
      z.work = forkFee s.live.length ∧
      forkSize z ≤ cells s+g.length+l.length+r.length+3*s.live.length := by
  let x := fan f s ⟨[],l⟩ ⟨[],r⟩
  obtain ⟨src,a,b,c,d,e⟩ := fan_spec f s ⟨[],l⟩ ⟨[],r⟩
  simp only [List.append_nil] at a b
  obtain ⟨u,_,p,h,_⟩ := turn_eq x.left x.src
  obtain ⟨v,w,q,j,k⟩ := turn_eq x.right ⟨[],g⟩
  have back : (turn x.left x.src).dst = s := by
    unfold x
    rw [src]
    have lhs : (fan f s ⟨[],l⟩ ⟨[],r⟩).left =
        ⟨s.live.reverse,(fan f s ⟨[],l⟩ ⟨[],r⟩).left.free⟩ :=
      congrArg (fun xs => Head.mk xs (fan f s ⟨[],l⟩ ⟨[],r⟩).left.free) a
    rw [lhs,turn_back,List.append_nil,List.reverse_reverse]
  unfold x at p w q k
  rw [a,List.length_reverse] at p
  rw [b,List.reverse_reverse,List.append_nil] at w
  rw [b,List.length_reverse,image_length] at q k
  refine ⟨back,w,u,v,?_,?_⟩
  · simp only [forkHeads,c,p,q,forkFee]
    omega
  · unfold x at back h j
    simp only [forkSize,forkHeads,back,h,j]
    simp only [cells,List.length_nil,zero_add] at k d e ⊢
    omega

def projectFork (z : Forked) : Copies := ⟨z.kept.live,z.made.live,z.work⟩

theorem fork_project (f : Bool → Bool → Bool) (s : Head) (g l r : List Bool) :
    projectFork (forkHeads f s g l r) = fork f s.live := by
  obtain ⟨back,data,_,_,cost,_⟩ := forkHeads_spec f s g l r
  rw [projectFork,back,data,cost,fork_eq]

theorem fork_measure (s : Head) (g l r : List Bool) :
    projectFork (forkHeads (fun _ _ => true) s g l r) = measure s.live :=
  fork_project _ s g l r

def copyHead := forkHeads (fun _ x => x)

theorem copyHead_eq (s : Head) (g l r : List Bool) :
    let z := copyHead s g l r
    z.kept = s ∧ z.made.live = s.live ∧ z.work = forkFee s.live.length := by
  have h : projectFork (copyHead s g l r) = duplicate s.live := fork_project _ s g l r
  rw [duplicate_eq] at h
  exact ⟨(forkHeads_spec (fun _ x => x) s g l r).1,
    congrArg Copies.made h,congrArg Copies.extra h⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.forkHeads_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.fork_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.fork_measure
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.copyHead_eq
