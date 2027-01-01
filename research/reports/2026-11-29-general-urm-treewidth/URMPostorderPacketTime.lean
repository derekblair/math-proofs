import URMPostorderPacketHead

namespace URMBitRun.Packet

abbrev Bits := List Bool

def unary (n : Nat) := List.replicate n true ++ [false]
def stride (p w : Nat) := 2*p + (w+3)
def file (p w m : Nat) (payload : Bits) :=
  unary p ++ unary w ++ unary m ++ payload

def finish (p w m : Nat) (payload tail : Bits) : State :=
  ⟨.done,tail,p,w,m,0,stride p w,0,[],payload⟩

private theorem name_run (p q c : Nat) (xs : Bits) :
    Run step ⟨.name,unary p ++ xs,q,0,0,0,c,0,[],[]⟩ (2*p+1)
      ⟨.weight,xs,q+p,0,0,0,c+2*p,0,[],[]⟩ := by
  induction p generalizing q c with
  | zero => exact .one rfl
  | succ p ih =>
    rw [Nat.mul_succ, show q+(p+1) = q+1+p by omega,
        show c+(2*p+2) = c+1+1+2*p by omega]
    exact .next rfl (.next rfl (ih _ _))

private theorem weight_run (w p q c : Nat) (xs : Bits) :
    Run step ⟨.weight,unary w ++ xs,p,q,0,0,c,0,[],[]⟩ (w+1)
      ⟨.count,xs,p,q+w,0,0,c+w,0,[],[]⟩ := by
  induction w generalizing q c with
  | zero => exact .one rfl
  | succ w ih =>
    rw [show q+(w+1) = q+1+w by omega, show c+(w+1) = c+1+w by omega]
    exact .next rfl (ih _ _)

private theorem count_run (m p w q c : Nat) (xs : Bits) :
    Run step ⟨.count,unary m ++ xs,p,w,q,q,c,0,[],[]⟩ (m+1)
      ⟨.row,xs,p,w,q+m,q+m,c,0,[],[]⟩ := by
  induction m generalizing q with
  | zero => exact .one rfl
  | succ m ih =>
    rw [show q+(m+1) = q+1+m by omega]
    exact .next rfl (ih _)

theorem header (p w m : Nat) (xs : Bits) :
    Run step (start (file p w m xs)) (2*p+w+m+3)
      ⟨.row,xs,p,w,m,m,stride p w,0,[],[]⟩ := by
  have h := name_run p 0 3 (unary w ++ (unary m ++ xs))
  simp only [Nat.zero_add] at h
  have g := h.append (weight_run w p 0 (3+2*p) (unary m ++ xs))
  simp only [Nat.zero_add] at g
  have k := g.append (count_run m p w 0 (3+2*p+w) xs)
  simp only [Nat.zero_add] at k
  rw [show 3+2*p+w = stride p w by unfold stride; omega,
    show 2*p+1+(w+1)+(m+1) = 2*p+w+m+3 by omega] at k
  simpa only [start,file,List.append_assoc] using k

private theorem copy_run (xs tail rev : Bits) (p w m n c : Nat) :
    Run step ⟨.copy,xs ++ tail,p,w,m,n,xs.length,c,rev,[]⟩ (xs.length+1)
      ⟨.restore,tail,p,w,m,n,0,c+xs.length,xs.reverse ++ rev,[]⟩ := by
  induction xs generalizing c rev with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show c+(xs.length+1) = c+1+xs.length by omega]
    exact .next rfl (ih _ _)

private theorem reset_run (xs rev : Bits) (p w m n c d : Nat) :
    Run step ⟨.restore,xs,p,w,m,n,c,d,rev,[]⟩ (d+1)
      ⟨.row,xs,p,w,m,n,c+d,0,rev,[]⟩ := by
  induction d generalizing c with
  | zero => exact .one rfl
  | succ d ih =>
    rw [show c+(d+1) = c+1+d by omega]
    exact .next rfl (ih _)

private theorem rows_run (xs tail rev : Bits) (p w m n l : Nat) (h : xs.length = n*l) :
    Run step ⟨.row,xs ++ tail,p,w,m,n,l,0,rev,[]⟩ (n*(2*l+3))
      ⟨.row,tail,p,w,m,0,l,0,xs.reverse ++ rev,[]⟩ := by
  induction n generalizing xs rev with
  | zero =>
    simp only [Nat.zero_mul,List.length_eq_zero_iff] at h
    subst xs
    rw [Nat.zero_mul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have a : (xs.take l).length = l := by rw [List.length_take]; omega
    have b : (xs.drop l).length = n*l := by rw [List.length_drop]; omega
    have first := copy_run (xs.take l) (xs.drop l ++ tail) rev p w m n 0
    rw [a,Nat.zero_add,← List.append_assoc,List.take_append_drop] at first
    have rest := reset_run (xs.drop l ++ tail) ((xs.take l).reverse ++ rev) p w m n 0 l
    rw [Nat.zero_add] at rest
    have all := (first.append rest).append (ih _ _ b)
    rw [← List.append_assoc,← List.reverse_append,List.take_append_drop] at all
    rw [Nat.succ_mul,show n*(2*l+3)+(2*l+3) = l+1+(l+1)+n*(2*l+3)+1 by omega]
    exact .next rfl all

private theorem turn_run (xs tail data : Bits) (p w m l : Nat) :
    Run step ⟨.turn,tail,p,w,m,0,l,0,xs,data⟩ (xs.length+1)
      ⟨.done,tail,p,w,m,0,l,0,[],xs.reverse ++ data⟩ := by
  induction xs generalizing data with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

def time (p w m : Nat) := 2*p+w+4*m+5+3*(m*stride p w)

theorem read (p w m : Nat) (xs tail : Bits) (len : xs.length = m*stride p w) :
    Run step (start (file p w m xs ++ tail)) (time p w m) (finish p w m xs tail) := by
  have a := (header p w m (xs ++ tail)).append (rows_run xs tail [] p w m m _ len)
  rw [List.append_nil] at a
  have b := turn_run xs.reverse tail [] p w m (stride p w)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have run := a.append (Run.next (t := ⟨.turn,tail,p,w,m,0,stride p w,0,xs.reverse,[]⟩) rfl b)
  rw [show 2*p+w+m+3+m*(2*stride p w+3)+(xs.length+1+1) = time p w m by
    rw [Nat.mul_add, Nat.mul_left_comm m 2, Nat.mul_comm m 3]; unfold time; omega] at run
  simpa only [file,List.append_assoc,finish] using run

/-- On a correctly framed file of N bits the time is exact, independent
of all record contents. The peak includes every stack, even the suffix. -/
theorem budget (p w m : Nat) (xs tail : Bits) (len : xs.length = m*stride p w) :
    let N := (file p w m xs).length
    time p w m ≤ 4*N ∧
    ∀ n s, Run step (start (file p w m xs ++ tail)) n s →
      n ≤ time p w m ∧ cells s ≤ 5*N + tail.length + 7 := by
  intro N
  have small : time p w m ≤ 4*N := by
    simp only [N,file,unary,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,time]
    omega
  refine ⟨small,fun n s run => ?_⟩
  have t := ((read p w m xs tail len).split rfl run).1
  have space := storage run
  rw [List.length_append] at space
  exact ⟨t,by unfold N at *; omega⟩

end URMBitRun.Packet

#print axioms URMBitRun.Packet.header
#print axioms URMBitRun.Packet.read
#print axioms URMBitRun.Packet.budget
