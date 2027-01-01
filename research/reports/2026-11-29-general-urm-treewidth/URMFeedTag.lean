import URMEmitInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head getBit putBit)
open KeyBits (tag tag_length)

/-- A table marker is a one, so the first tag can absorb it.
The same loop also reads an unmarked record. -/
inductive Point where
  | read
  | save (x : Bool)
  | test (x : Bool)
  | done

structure Scan where
  pc : Point
  source : Head
  kept : Head

def step (s : Scan) : Option (ℕ × Scan) :=
  match s.pc with
  | .read =>
    match getBit s.source with
    | none => some (1,{s with pc := .done})
    | some (x,u) => some (3,{s with pc := .save x, source := u})
  | .save x => some (2,{s with pc := .test x, kept := putBit x s.kept})
  | .test x => some (1,{s with pc := if x then .read else .done})
  | .done => none

inductive Path : Scan → ℕ → ℕ → Scan → Prop where
  | nil (s) : Path s 0 0 s
  | cons {s u v : Scan} {a p q : ℕ} (go : step s = some (p,u)) (tail : Path u a q v) :
      Path s (1+a) (p+q) v

/-- The structural argument is the live side. Both terminating
zeros are saved, including when the corresponding dimension is zero. -/
def peelBits : List Bool → List Bool → Head → ℕ → Scan × ℕ
  | [], f, d, p => (⟨.done,⟨[],f⟩,d⟩,p+1)
  | false::xs, f, d, p => (⟨.done,⟨xs,false::f⟩,putBit false d⟩,p+6)
  | true::xs, f, d, p => peelBits xs (true::f) (putBit true d) (p+6)

def peel (s d : Head) (p : ℕ) := peelBits s.live s.free d p

theorem peel_path (s d : Head) (p : ℕ) :
    ∃ i q, Path ⟨.read,s,d⟩ i q (peel s d p).1 ∧ (peel s d p).2 = p+q ∧
      step (peel s d p).1 = none := by
  obtain ⟨xs,f⟩ := s
  induction xs generalizing f d p with
  | nil =>
    have a : step ⟨.read,⟨[],f⟩,d⟩ = some (1,(peel ⟨[],f⟩ d p).1) := rfl
    exact ⟨_,_,Path.cons a (.nil _),rfl,rfl⟩
  | cons x xs ih =>
    let h : Head := ⟨xs,x::f⟩
    let u : Scan := ⟨.save x,h,d⟩
    let v : Scan := ⟨.test x,h,putBit x d⟩
    have a : step ⟨.read,⟨x::xs,f⟩,d⟩ = some (3,u) := rfl
    have b : step u = some (2,v) := rfl
    cases x with
    | false =>
      have c : step v = some (1,(peel ⟨false::xs,f⟩ d p).1) := rfl
      exact ⟨_,_,Path.cons a (.cons b (.cons c (.nil _))),rfl,rfl⟩
    | true =>
      have c : step v = some (1,Scan.mk .read h (putBit true d)) := rfl
      obtain ⟨i,q,path,fee,stop⟩ := ih (true::f) (putBit true d) (p+6)
      refine ⟨1+(1+(1+i)),3+(2+(1+q)),.cons a (.cons b (.cons c path)),?_,stop⟩
      exact fee.trans (by omega)

theorem peel_tag (n : ℕ) (xs f g : List Bool) (p : ℕ) :
    let w := (tag n []).reverse
    peel ⟨tag n xs,f⟩ ⟨g,[]⟩ p =
      (⟨.done,⟨xs,w ++ f⟩,⟨w ++ g,[]⟩⟩,p+6*(n+1)) := by
  induction n generalizing f g p with
  | zero => rfl
  | succ n ih =>
    change peel ⟨tag n xs,true::f⟩ ⟨true::g,[]⟩ (p+6) = _
    rw [ih]
    simp only [tag,List.reverse_cons,List.append_assoc,List.singleton_append,
      show p+6+6*(n+1) = p+6*(n.succ+1) by omega]

def header (s : Head) :=
  let u := peel s blank 0
  peel u.1.source u.1.kept u.2

def headBits (n m : ℕ) := tag n [] ++ tag m []

theorem append_tag (n : ℕ) (xs : List Bool) : tag n [] ++ xs = tag n xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tag,List.cons_append,ih,tag]

theorem header_eq (n m : ℕ) (xs f : List Bool) :
    let w := (headBits n m).reverse
    header ⟨headBits n m ++ xs,f⟩ =
      (⟨.done,⟨xs,w ++ f⟩,⟨w,[]⟩⟩,6*(n+m+2)) := by
  intro w
  unfold w headBits
  rw [List.reverse_append,List.append_assoc,append_tag,append_tag]
  simp only [header,List.append_assoc,blank,peel_tag,
    List.append_nil,zero_add,show 6*(n+1)+6*(m+1) = 6*(n+m+2) by omega]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.peel_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.peel_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.append_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.header_eq
