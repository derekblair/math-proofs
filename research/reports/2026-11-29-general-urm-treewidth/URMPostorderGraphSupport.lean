import URMPostorderGraphLabels

/-!
From the actual endpoint columns to the ordered incident labels used
by the separator search. The dictionary is counted, so one zero-bit
vertex remains distinguishable from no vertices.
-/
namespace URMBitRun.Graph.Labels
open Trial URMSeparator

variable {p w : Nat}

def labels (es : List (Row p w)) := es.foldr push ([] : List (BitVec p))

theorem eq_labels (es : List (Row p w)) :
    (labels es).map BitVec.toNat = Build.labels names es := by
  have put (x : BitVec p) (ds : List (BitVec p)) :
      (Dict.insert x ds).map BitVec.toNat =
        if x.toNat ∈ ds.map BitVec.toNat then ds.map BitVec.toNat
        else x.toNat::ds.map BitVec.toNat := by
    simp [List.mem_map,BitVec.toNat_inj,Dict.insert,apply_ite]
  unfold labels Build.labels
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons,push,put,put,ih,List.flatMap_cons,List.cons_append,List.cons_append,
      List.nil_append,Shape.distinct,Shape.distinct]
    rfl

private def col (f : Row p w → BitVec p) (rs : List (Row p w)) :=
  rs.flatMap fun e => (word (f e)).reverse

private theorem length_col (f : Row p w → BitVec p) (rs : List (Row p w)) :
    (col f rs).length = rs.length*p := by
  induction rs with
  | nil => simp [col]
  | cons e es ih =>
    unfold col at *
    rw [List.flatMap_cons,List.length_append,List.length_reverse,length_word,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

def first (e : Row p w) := e.1.1
def second (e : Row p w) := e.1.2

theorem layout (es : List (Row p w)) :
    (columns es).x = col first es.reverse ∧ (columns es).y = col second es.reverse := by
  unfold columns
  generalize es.reverse = rs
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rs ih =>
    rw [List.foldr_cons,Graph.push]
    simp only [ih,col,List.flatMap_cons,first,second]
    exact ⟨trivial,trivial⟩

private theorem collect (M n : Nat) (a b : Word) (rs : List (Row p w))
    (ds : List (BitVec p)) (le : ds.length+2*rs.length ≤ 2*M) :
    ∃ i, i ≤ rs.length * cost M p ∧ Run step
      ⟨.row,rs.length,n,p,0,col first rs,col second rs,a,b,.done,Dict.idle ds⟩ i
      ⟨.row,0,n+rs.length,p,0,[],[],(col first rs).reverse ++ a,(col second rs).reverse ++ b,
        .done,Dict.idle (rs.reverse.foldr push ds)⟩ := by
  induction rs generalizing n a b ds with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons e rs ih =>
    rw [List.length_cons] at le
    obtain ⟨i,h,r⟩ := one rs.length n M (col first rs) (col second rs) a b e ds (by omega)
    have small : (push e ds).length ≤ ds.length+2 :=
      Nat.le_trans (size _ _) (Nat.succ_le_succ (size _ _))
    obtain ⟨j,g,u⟩ := ih (n+1) (word e.1.1 ++ a) (word e.1.2 ++ b) (push e ds) (by omega)
    rw [List.length_cons,Nat.succ_mul,List.reverse_cons,List.foldr_append,
      List.foldr_cons,List.foldr_nil,show n+(rs.length+1) = n+1+rs.length by omega]
    have cons (f : Row p w → BitVec p) :
        col f (e::rs) = (word (f e)).reverse ++ col f rs := List.flatMap_cons
    rw [cons,cons,List.reverse_append,List.reverse_append,List.reverse_reverse,
      List.reverse_reverse,List.append_assoc,List.append_assoc]
    exact ⟨i+j,by omega,r.append u⟩

private theorem rewind (n p : Nat) (a b x y : Word) (d : Dict.State)
    (len : a.length = b.length) :
    Run step ⟨.rewind,0,n,p,0,x,y,a,b,d⟩ (a.length+1)
      ⟨.reset,0,n,p,0,a.reverse ++ x,b.reverse ++ y,[],[],d⟩ := by
  induction a generalizing b x y with
  | nil =>
    simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at len
    subst b; exact .one rfl
  | cons e a ih =>
    cases b with
    | nil => simp at len
    | cons f b =>
      rw [List.length_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
      exact .next rfl (ih _ _ _ (Nat.succ.inj len))

private theorem reset (m n p : Nat) (x y : Word) (d : Dict.State) :
    Run step ⟨.reset,m,n,p,0,x,y,[],[],d⟩ (n+1) ⟨.done,m+n,0,p,0,x,y,[],[],d⟩ := by
  induction n generalizing m with
  | zero => exact .one rfl
  | succ n ih => rw [show m+(n+1) = m+1+n by omega]; exact .next rfl (ih _)

def start (es : List (Row p w)) : State :=
  ⟨.row,es.length,0,p,0,(columns es).x,(columns es).y,[],[],.done,Dict.idle (p := p) []⟩

def finish (es : List (Row p w)) : State :=
  {start es with pc := .done, dict := (.done,Dict.idle (labels es))}

def time (m p : Nat) := m * cost m p + (m*p+m+3)

theorem build (es : List (Row p w)) :
    ∃ n, n ≤ time es.length p ∧ Run step (start es) n (finish es) := by
  obtain ⟨i,h,r⟩ := collect es.length 0 [] [] es.reverse [] (by simp)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Nat.zero_add] at h r
  have turn := rewind es.length p (col first es.reverse).reverse (col second es.reverse).reverse
    [] [] (.done,Dict.idle (labels es)) (by simp only [List.length_reverse,length_col])
  simp only [List.length_reverse,length_col,List.reverse_reverse,List.append_nil] at turn
  have last := reset 0 es.length p (col first es.reverse) (col second es.reverse)
    (.done,Dict.idle (labels es))
  rw [Nat.zero_add] at last
  simp only [start,finish,(layout es).1,(layout es).2]
  refine ⟨_,?_,r.append (.next rfl (turn.append last))⟩
  unfold time; omega

theorem budget (es : List (Row p w)) :
    let N := (packet es).length
    ∃ n, n ≤ 6*N*N+N ∧ Span step credit (3*N+1) (start es) n (finish es) := by
  intro N
  obtain ⟨n,h,r⟩ := build es
  have size : N = p+w+4*es.length+3+2*(es.length*p)+es.length*w := by
    simp only [N,packet,Packet.file,Packet.unary,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,length_payload,Packet.stride,Nat.mul_add,
      Nat.mul_left_comm es.length 2,Nat.mul_comm es.length 3]
    omega
  have oneLe : cost es.length p ≤ 6*N := by
    simp only [cost,Dict.time,Probe.time,Nat.mul_add,
      Nat.mul_comm _ 3,Nat.mul_comm _ 4,Nat.mul_assoc,Nat.mul_left_comm es.length 3]
    omega
  have bound {u v : State} {i : Nat} (a : Run step u i v) (le : credit u ≤ 3*N+1) :
      Span step credit (3*N+1) u i v := by
    induction a with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))
  refine ⟨n,?_,bound r ?_⟩
  · have := Nat.mul_le_mul (show es.length ≤ N by omega) oneLe
    unfold time at h
    rw [Nat.mul_comm N] at this
    omega
  · simp only [credit,start,(layout es).1,(layout es).2,length_col,List.length_reverse,
      Dict.credit,Dict.idle,Probe.start,Probe.cells,Dict.length_file,List.length_nil,Nat.zero_mul]
    omega

end URMBitRun.Graph.Labels

#print axioms URMBitRun.Graph.Labels.eq_labels
#print axioms URMBitRun.Graph.Labels.layout
#print axioms URMBitRun.Graph.Labels.build
#print axioms URMBitRun.Graph.Labels.budget
