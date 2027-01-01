import URMPostorderGraphChain
import URMPostorderGraphVolume

/-!
Each bag replaces its two child flags, if any, by just one flag.
Subtree induction admits arbitrary waiting flags and output suffix.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Trim
open URMSeparator
open Trial (Word)
open Claim (Pred)
variable {p w : Nat}

def shape (es : List (Row p w)) : Bags → Pred p w → Shape Nat
  | .empty,_ => .nil
  | .bag s _ l r,f =>
    let g := Shape.here names s
    let u := Claim.keep f g
    Shape.branch (chain 0 (es.map (Claim.take f g)))
      (Shape.branch (shape es l u) (shape es r (Claim.after u l)))

def rate (m : Nat) := 2*m+5+m*(2*m+1)

def atBlock (t : Mask.Tape) (f : Word) (o : File) : State := ⟨.scan false [],t,f,o,false⟩

private theorem line (es : List (Row p w)) (h : Pred p w) (b : Bool)
    (t : Mask.Tape) (f : Word) (o : File) :
    let u := es.map h
    Run step (atBlock ((Claim.block es b h).reverse++t) f o) es.length
      ⟨.scan (live (chain 0 u)) u,.head b::t,f,o,false⟩ := by
  have r := scan (es.map h) 0 (.head b::t) f o
  simp only [List.length_map,List.map_map,Function.comp_def] at r
  simp only [Claim.block,List.reverse_cons,List.append_assoc,List.singleton_append]
  exact r

private theorem leaf (es : List (Row p w)) (h : Pred p w)
    (t : Mask.Tape) (f : Word) (o : File) :
    let a := Shape.branch (chain 0 (es.map h)) (.nil : Shape Nat)
    ∃ n, n ≤ rate es.length ∧
      Run step (atBlock ((Claim.block es false h).reverse++t) f o) n
        (atBlock t (live a::f) (code a++o)) := by
  have u := work_le 0 (es.map h)
  rw [List.length_map,Nat.zero_add] at u
  refine ⟨_,?_,(line es h false t f o).append (.next rfl (attach _ .nil t f o))⟩
  rw [List.length_map,rate]; omega

private theorem fork (es : List (Row p w)) (h : Pred p w) (x y : Shape Nat)
    (t : Mask.Tape) (f : Word) (o : File) :
    let a := Shape.branch (chain 0 (es.map h)) (Shape.branch x y)
    ∃ n, n ≤ rate es.length ∧
      Run step (atBlock ((Claim.block es true h).reverse++t) (live x::live y::f)
        (code x++(code y++o))) n (atBlock t (live a::f) (code a++o)) := by
  have u := work_le 0 (es.map h)
  rw [List.length_map,Nat.zero_add] at u
  have z := attach (es.map h) (Shape.branch x y) t f o
  dsimp only at z
  rw [live_branch,code_branch] at z
  refine ⟨_,?_,(line es h true t _ _).append (.next rfl (.next rfl z))⟩
  rw [List.length_map,rate]; omega

theorem visit (es : List (Row p w)) {d : Bags} {s u : Frame.Stack}
    (a : Traversal.Written p d s u) (h : Pred p w) (t : Mask.Tape) (f : Word) (o : File) :
    let q := shape es d h
    ∃ n, n ≤ Claim.count d * rate es.length ∧
      Run step (atBlock ((Claim.file es d h).reverse++t) f o) n
        (atBlock t (live q::f) (code q++o)) := by
  induction a generalizing h t f o with
  | leaf v s =>
    simp only [Claim.file,Claim.count,Coverage.fork,shape,List.append_nil,Nat.add_zero,Nat.one_mul]
    exact leaf es _ t f o
  | @fork v j l r _ _ _ a _ il ir =>
    let g := Shape.here names (Reply.ids v)
    let k := Claim.keep h g
    let x := shape es l k
    let y := shape es r (Claim.after k l)
    let z := (Claim.block es true (Claim.take h g)).reverse++t
    obtain ⟨n,b,R⟩ := ir (Claim.after k l) ((Claim.file es l k).reverse++z) f o
    obtain ⟨m,c,L⟩ := il k z (live y::f) (code y++o)
    obtain ⟨i,e,F⟩ := fork es (Claim.take h g) x y t f o
    simp only [Claim.file,(Coverage.nonempty a).1,shape,List.reverse_append,List.append_assoc,
      Claim.count,Nat.add_mul,Nat.one_mul]
    exact ⟨_,by omega,R.append (L.append F)⟩

def ordered (es : List (Row p w)) := shape es (Owners.bags es) (fun _ => true)
def output (es : List (Row p w)) := code (ordered es)
def time (m d : Nat) := (2*d+1)*rate m+1

theorem pass (es : List (Row p w)) {o : Frame.Stack}
    (h : Traversal.Written p (Owners.bags es) [] o) :
    ∃ n, n ≤ time es.length (Build.labels names es).length ∧
      Run step (start (Owners.output es)) n (finish (output es)) := by
  obtain ⟨n,l,r⟩ := visit es h (fun _ => true) [] [] []
  simp only [List.append_nil] at r
  have le : Claim.count (Owners.bags es) ≤ 2*(Build.labels names es).length+1 :=
    Volume.visits _ _ (Shape.distinct_nodup _) _ _
  exact ⟨_,Nat.succ_le_succ (Nat.le_trans l (Nat.mul_le_mul_right _ le)),r.append (.one rfl)⟩

end URMBitRun.Graph.Trim

#print axioms URMBitRun.Graph.Trim.visit
#print axioms URMBitRun.Graph.Trim.pass
