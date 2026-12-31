import URMPostorderPacketPass

/-!
Generate the actual all-ones word of the direct algorithm from the
unary slot count. No logarithm or multiplication in the transition.
The two sweeps have different finite pulse lengths. Each pulse tick
writes exactly one bit to the trial stack.
-/
namespace URMBitRun.Graph.Width
open Trial

def key (b : Nat) := ((b+1).log2+3)*(15*b+2)
def proposal (b : Nat) := ((b+1).log2+4)*(7*b+1)+1
def total (b : Nat) := key b + (key b + proposal b)

theorem expand (b : Nat) :
    total b = (b+1).log2*(37*b+5)+(118*b+17) := by
  simp only [total,key,proposal,Nat.add_mul,Nat.mul_add,← Nat.mul_assoc,
    Nat.mul_right_comm (b+1).log2 _ b]
  omega

inductive Mode where
  | sweep (base : Bool)
  | pulse (base last : Bool) (left : Fin 119)
  | rewind
  | half (odd : Bool)
  | restore
  | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  slots : Nat
  back : Nat
  number : Nat
  spare : Nat
  out : Word
  deriving DecidableEq, Repr

def block (base : Bool) : Fin 119 := if base then 118 else 37
def tail (base : Bool) : Fin 119 := if base then 17 else 5

def step : State → Option State
  | ⟨.sweep u,0,r,n,0,x⟩ =>
    some ⟨.pulse u true (tail u),0,r,n+u.toNat,0,x⟩
  | ⟨.sweep u,b+1,r,n,0,x⟩ =>
    some ⟨.pulse u false (block u),b,r+1,n+u.toNat,0,x⟩
  | ⟨.pulse u e ⟨0,_⟩,b,r,n,0,x⟩ =>
    some ⟨if e then .rewind else .sweep u,b,r,n,0,x⟩
  | ⟨.pulse u e ⟨k+1,h⟩,b,r,n,0,x⟩ =>
    some ⟨.pulse u e ⟨k,Nat.lt_of_succ_lt h⟩,b,r,n,0,true::x⟩
  | ⟨.rewind,b,r+1,n,0,x⟩ => some ⟨.rewind,b+1,r,n,0,x⟩
  | ⟨.rewind,b,0,n,0,x⟩ => some ⟨.half false,b,0,n,0,x⟩
  | ⟨.half odd,b,0,n+1,s,x⟩ => some ⟨.half (!odd),b,0,n,s+odd.toNat,x⟩
  | ⟨.half _,b,0,0,0,x⟩ => some ⟨.done,b,0,0,0,x⟩
  | ⟨.half _,b,0,0,s+1,x⟩ => some ⟨.restore,b,0,0,s+1,x⟩
  | ⟨.restore,b,0,n,s+1,x⟩ => some ⟨.restore,b,0,n+1,s,x⟩
  | ⟨.restore,b,0,n,0,x⟩ => some ⟨.sweep false,b,0,n,0,x⟩
  | _ => none

/-- Nine bits suffice for 483 control states. -/
def cells (s : State) := 9+s.slots+s.back+s.number+s.spare+s.out.length

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s + 1 := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals subst t; simp only [cells,List.length_cons]; grind [Bool.toNat_le]

private theorem pulse (u e : Bool) (k : Fin 119) (b r n i : Nat) :
    Run step ⟨.pulse u e k,b,r,n,0,ones i⟩ (k.val+1)
      ⟨if e then .rewind else .sweep u,b,r,n,0,ones (i+k.val)⟩ := by
  obtain ⟨k,h⟩ := k
  induction k generalizing i with
  | zero => exact .one rfl
  | succ k ih =>
    change Run step _ (k+1+1) ⟨_,_,_,_,_,ones (i+(k+1))⟩
    rw [show i+(k+1) = i+1+k by omega]
    exact .next rfl (ih (i+1) (Nat.lt_of_succ_lt h))

private theorem forward (u : Bool) (b r n i : Nat) :
    Run step ⟨.sweep u,b,r,n,0,ones i⟩
      (b*((block u).val+2)+((tail u).val+2))
      ⟨.rewind,0,r+b,n+(b+1)*u.toNat,0,ones (i+b*(block u).val+(tail u).val)⟩ := by
  induction b generalizing r n i with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.one_mul]
    exact .next rfl (pulse u true _ _ _ _ _)
  | succ b ih =>
    have a := (pulse u false (block u) b (r+1) (n+u.toNat) i).append
      (ih (r+1) (n+u.toNat) (i+(block u).val))
    rw [Nat.succ_mul,Nat.succ_mul (b+1),Nat.succ_mul b (block u).val,
      show r+(b+1) = r+1+b by omega,
      show n+((b+1)*u.toNat+u.toNat) = n+u.toNat+(b+1)*u.toNat by omega,
      show i+(b*(block u).val+(block u).val) = i+(block u).val+b*(block u).val by omega,
      show b*((block u).val+2)+((block u).val+2)+((tail u).val+2) =
        (block u).val+1+(b*((block u).val+2)+((tail u).val+2))+1 by omega]
    exact .next rfl a

private theorem rewind (b r n : Nat) (x : Word) :
    Run step ⟨.rewind,b,r,n,0,x⟩ (r+1) ⟨.half false,b+r,0,n,0,x⟩ := by
  induction r generalizing b with
  | zero => exact .one rfl
  | succ r ih =>
    rw [show b+(r+1) = b+1+r by omega]
    exact .next rfl (ih _)

theorem initial (b : Nat) :
    Run step ⟨.sweep true,b,0,0,0,[]⟩ (121*b+20)
      ⟨.half false,b,0,b+1,0,ones (118*b+17)⟩ := by
  have r := forward true b 0 0 0
  simp only [block,tail,ite_true,Bool.toNat_true,Nat.mul_one,Nat.zero_add] at r
  change Run step _ (b*120+19) ⟨_,_,_,_,_,ones (b*118+17)⟩ at r
  rw [show 121*b+20 = b*120+19+(b+1) by omega,Nat.mul_comm 118]
  simpa only [Nat.zero_add,ones,List.replicate_zero] using r.append (rewind 0 b _ _)

theorem extra (b n i : Nat) :
    Run step ⟨.sweep false,b,0,n,0,ones i⟩ (40*b+8)
      ⟨.half false,b,0,n,0,ones (i+(37*b+5))⟩ := by
  have r := forward false b 0 n i
  simp only [block,tail,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.mul_zero,
    Nat.add_zero,Nat.zero_add] at r
  change Run step _ (b*39+7) ⟨_,_,_,_,_,ones (i+b*37+5)⟩ at r
  rw [show 40*b+8 = b*39+7+(b+1) by omega, Nat.mul_comm 37,← Nat.add_assoc i]
  simpa only [Nat.zero_add] using r.append (rewind 0 b _ _)

end URMBitRun.Graph.Width

#print axioms URMBitRun.Graph.Width.expand
#print axioms URMBitRun.Graph.Width.step
#print axioms URMBitRun.Graph.Width.growth
#print axioms URMBitRun.Graph.Width.initial
#print axioms URMBitRun.Graph.Width.extra
