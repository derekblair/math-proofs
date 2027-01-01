import URMPostorderGraphHalve

/-!
Produce the three unary gate clocks from the slot count alone.
Two synchronized key stacks receive a mark together. A third
stack holds the proposal width. They enter the gate in place.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Counters
open Trial

inductive Mode where
  | sweep (base : Bool)
  | emit (base last : Bool) (left : Fin 46) (low : Fin 29)
  | rewind
  | half (odd : Bool)
  | restore
  | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  slots : Nat
  back : Nat
  n : Nat
  q : Nat
  j : Nat
  h : Nat
  deriving DecidableEq, Repr

def pairs (u e : Bool) : Fin 46 := if u then if e then 6 else 45 else if e then 2 else 15
def singles (u e : Bool) : Fin 29 := if u then if e then 5 else 28 else if e then 1 else 7

def step : State → Option State
  | ⟨.sweep u,0,r,n,0,j,h⟩ =>
    some ⟨.emit u true (pairs u true) (singles u true),0,r,n+u.toNat,0,j,h⟩
  | ⟨.sweep u,b+1,r,n,0,j,h⟩ =>
    some ⟨.emit u false (pairs u false) (singles u false),b,r+1,n+u.toNat,0,j,h⟩
  | ⟨.emit u e ⟨i+1,v⟩ a,b,r,n,0,j,h⟩ =>
    some ⟨.emit u e ⟨i,Nat.lt_of_succ_lt v⟩ a,b,r,n,0,j+1,h⟩
  | ⟨.emit u e ⟨0,_⟩ ⟨i+1,v⟩,b,r,n,0,j,h⟩ =>
    some ⟨.emit u e 0 ⟨i,Nat.lt_of_succ_lt v⟩,b,r,n,0,j,h+1⟩
  | ⟨.emit u e ⟨0,_⟩ ⟨0,_⟩,b,r,n,0,j,h⟩ =>
    some ⟨if e then .rewind else .sweep u,b,r,n,0,j,h⟩
  | ⟨.rewind,b,r+1,n,0,j,h⟩ => some ⟨.rewind,b+1,r,n,0,j,h⟩
  | ⟨.rewind,b,0,n,0,j,h⟩ => some ⟨.half false,b,0,n,0,j,h⟩
  | ⟨.half o,b,0,n+1,q,j,h⟩ => some ⟨.half (!o),b,0,n,q+o.toNat,j,h⟩
  | ⟨.half _,b,0,0,0,j,h⟩ => some ⟨.done,b,0,0,0,j,h⟩
  | ⟨.half _,b,0,0,q+1,j,h⟩ => some ⟨.restore,b,0,0,q+1,j,h⟩
  | ⟨.restore,b,0,n,0,j,h⟩ => some ⟨.sweep false,b,0,n,0,j,h⟩
  | ⟨.restore,b,0,n,q+1,j,h⟩ => some ⟨.restore,b,0,n+1,q,j,h⟩
  | _ => none

def cells (s : State) := 13+s.slots+s.back+s.n+s.q+2*s.j+s.h

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s + 2 := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals subst t; simp only [cells]; grind [Bool.toNat_le]

private theorem low (u e : Bool) (a : Fin 29) (b r n j h : Nat) :
    Run step ⟨.emit u e 0 a,b,r,n,0,j,h⟩ (a.val+1)
      ⟨if e then .rewind else .sweep u,b,r,n,0,j,h+a.val⟩ := by
  obtain ⟨a,v⟩ := a
  induction a generalizing h with
  | zero => exact .one rfl
  | succ a ih =>
    change Run step _ (a+1+1) ⟨_,_,_,_,_,_,h+(a+1)⟩
    rw [show h+(a+1) = h+1+a by omega]
    exact .next rfl (ih (h+1) (Nat.lt_of_succ_lt v))

private theorem pulse (u e : Bool) (i : Fin 46) (a : Fin 29) (b r n j h : Nat) :
    Run step ⟨.emit u e i a,b,r,n,0,j,h⟩ (i.val+a.val+1)
      ⟨if e then .rewind else .sweep u,b,r,n,0,j+i.val,h+a.val⟩ := by
  obtain ⟨i,v⟩ := i
  induction i generalizing j with
  | zero =>
    change Run step _ (0+a.val+1) _
    rw [Nat.zero_add]
    exact low _ _ _ _ _ _ _ _
  | succ i ih =>
    change Run step _ (i+1+a.val+1) ⟨_,_,_,_,_,j+(i+1),_⟩
    rw [show j+(i+1) = j+1+i by omega,Nat.succ_add]
    exact .next rfl (ih (j+1) (Nat.lt_of_succ_lt v))

def price (u e : Bool) := (pairs u e).val+(singles u e).val+2

private theorem forward (u : Bool) (b r n j h : Nat) :
    Run step ⟨.sweep u,b,r,n,0,j,h⟩ (b*price u false+price u true)
      ⟨.rewind,0,r+b,n+(b+1)*u.toNat,0,
        j+b*(pairs u false).val+(pairs u true).val,
        h+b*(singles u false).val+(singles u true).val⟩ := by
  induction b generalizing r n j h with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.one_mul]
    exact .next rfl (pulse u true _ _ _ _ _ _ _)
  | succ b ih =>
    let x := (pairs u false).val
    let y := (singles u false).val
    have a := (pulse u false (pairs u false) (singles u false) b (r+1) (n+u.toNat) j h).append
      (ih (r+1) (n+u.toNat) (j+x) (h+y))
    rw [Nat.succ_mul b (price u false),Nat.succ_mul (b+1),
      Nat.succ_mul b (pairs u false).val,Nat.succ_mul b (singles u false).val,
      show r+(b+1) = r+1+b by omega,
      show n+((b+1)*u.toNat+u.toNat) = n+u.toNat+(b+1)*u.toNat by omega,
      show j+(b*x+x) = j+x+b*x by omega,show h+(b*y+y) = h+y+b*y by omega,
      show b*price u false+price u false+price u true =
        x+y+1+(b*price u false+price u true)+1 by unfold price x y; omega]
    exact .next rfl a

private theorem rewind (b r n j h : Nat) :
    Run step ⟨.rewind,b,r,n,0,j,h⟩ (r+1) ⟨.half false,b+r,0,n,0,j,h⟩ := by
  induction r generalizing b with
  | zero => exact .one rfl
  | succ r ih =>
    rw [show b+(r+1) = b+1+r by omega]
    exact .next rfl (ih _)

private theorem extra (b n j h : Nat) :
    Run step ⟨.sweep false,b,0,n,0,j,h⟩ (25*b+6)
      ⟨.half false,b,0,n,0,j+(15*b+2),h+(7*b+1)⟩ := by
  have r := forward false b 0 n j h
  simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at r
  change Run step _ (b*24+5) ⟨_,_,_,_,_,j+b*15+2,h+b*7+1⟩ at r
  rw [show 25*b+6 = b*24+5+(b+1) by omega,Nat.mul_comm 15,Nat.mul_comm 7,
      ← Nat.add_assoc j,← Nat.add_assoc h]
  simpa only [Nat.zero_add] using r.append (rewind 0 b _ _ _)

private theorem halve (b n q j h : Nat) :
    ∃ odd, Run step ⟨.half false,b,0,n,q,j,h⟩ n ⟨.half odd,b,0,0,q+n/2,j,h⟩ := by
  match n with
  | 0 => exact ⟨false,.nil _⟩
  | 1 => exact ⟨true,.one rfl⟩
  | n+2 =>
    obtain ⟨odd,r⟩ := halve b n (q+1) j h
    rw [show q+(n+2)/2 = q+1+n/2 by omega]
    exact ⟨odd,.next rfl (.next rfl r)⟩

private theorem restore (b n q j h : Nat) :
    Run step ⟨.restore,b,0,n,q,j,h⟩ (q+1) ⟨.sweep false,b,0,n+q,0,j,h⟩ := by
  induction q generalizing n with
  | zero => exact .one rfl
  | succ q ih =>
    rw [show n+(q+1) = n+1+q by omega]
    exact .next rfl (ih _)

private theorem loop (b n j h : Nat) (le : n ≤ b+1) :
    ∃ k, k ≤ n.log2*(27*b+10)+2 ∧
      Run step ⟨.half false,b,0,n,0,j,h⟩ k
        ⟨.done,b,0,0,0,n.log2*(15*b+2)+j,n.log2*(7*b+1)+h⟩ := by
  obtain ⟨odd,r⟩ := halve b n 0 j h
  rw [Nat.zero_add] at r
  rw [Nat.log2_def n]
  split
  · obtain ⟨k,small,body⟩ := loop b (n/2) (j+(15*b+2)) (h+(7*b+1)) (by omega)
    have turn : Run step ⟨.half odd,b,0,0,n/2,j,h⟩ 1 ⟨.restore,b,0,0,n/2,j,h⟩ := by
      have pos : 0 < n/2 := by omega
      cases eq : n/2 with
      | zero => omega
      | succ => exact .one rfl
    have z := restore b 0 (n/2) j h
    rw [Nat.zero_add] at z
    rw [Nat.succ_mul (n/2).log2,Nat.succ_mul (n/2).log2,Nat.succ_mul (n/2).log2,
      show (n/2).log2*(15*b+2)+(15*b+2)+j = (n/2).log2*(15*b+2)+(j+(15*b+2)) by omega,
      show (n/2).log2*(7*b+1)+(7*b+1)+h = (n/2).log2*(7*b+1)+(h+(7*b+1)) by omega]
    refine ⟨_,?_,((((r.append turn).append z).append (extra _ _ _ _)).append body)⟩
    omega
  · rw [show n/2 = 0 by omega] at r
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ⟨n+1,by omega,r.append (.one rfl)⟩
termination_by n
decreasing_by omega

def start (b : Nat) : State := ⟨.sweep true,b,0,0,0,0,0⟩
def finish (b : Nat) : State := ⟨.done,b,0,0,0,Width.key b,Width.proposal b⟩
def time (b : Nat) := 76*b+16+(b+1).log2*(27*b+10)
def space (b : Nat) := 13+b+2*time b

theorem generate (b : Nat) :
    ∃ k, k ≤ time b ∧ Span step cells (space b) (start b) k (finish b) := by
  have r := forward true b 0 0 0 0
  simp only [Bool.toNat_true,Nat.mul_one,Nat.zero_add] at r
  change Run step _ (b*75+13) ⟨_,_,_,_,_,b*45+6,b*28+5⟩ at r
  have s := rewind 0 b (b+1) (b*45+6) (b*28+5)
  rw [Nat.zero_add] at s
  obtain ⟨k,le,body⟩ := loop b (b+1) (b*45+6) (b*28+5) (Nat.le_refl _)
  have eq : finish b = ⟨.done,b,0,0,0,(b+1).log2*(15*b+2)+(b*45+6),
      (b+1).log2*(7*b+1)+(b*28+5)⟩ := by
    unfold finish Width.key Width.proposal
    rw [Nat.add_mul,Nat.add_mul (b+1).log2]
    congr 1 <;> omega
  have bounded {x y : State} {m : Nat} (u : Run step x m y)
      (ok : cells x+2*m ≤ space b) : Span step cells (space b) x m y := by
    induction u with
    | nil => exact .stop (by omega)
    | next e _ ih =>
      have := growth _ _ e
      exact .next (by omega) e (ih (by omega))
  rw [eq]
  refine ⟨_,?_,bounded ((r.append s).append body) ?_⟩
  · unfold time; omega
  · simp only [space,time,cells,start]; omega

end URMBitRun.Graph.Counters

#print axioms URMBitRun.Graph.Counters.step
#print axioms URMBitRun.Graph.Counters.growth
#print axioms URMBitRun.Graph.Counters.generate
