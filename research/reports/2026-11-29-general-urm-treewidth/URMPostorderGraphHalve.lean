import URMPostorderGraphWidth

/-!
Alternate a control bit while popping the unary number. One mark per
pair survives. A nonempty quotient triggers another sweep, including
the last sweep for quotient one. All scratch is empty at handoff.
-/
namespace URMBitRun.Graph.Width
open Trial

private theorem pairs (b n s : Nat) (x : Word) :
    ∃ odd, Run step ⟨.half false,b,0,n,s,x⟩ n ⟨.half odd,b,0,0,s+n/2,x⟩ := by
  match n with
  | 0 => exact ⟨false,.nil _⟩
  | 1 => exact ⟨true,.one rfl⟩
  | n+2 =>
    obtain ⟨odd,h⟩ := pairs b n (s+1) x
    rw [show s+(n+2)/2 = s+1+n/2 by omega]
    exact ⟨odd,.next rfl (.next rfl h)⟩

private theorem restore (b n s : Nat) (x : Word) :
    Run step ⟨.restore,b,0,n,s,x⟩ (s+1) ⟨.sweep false,b,0,n+s,0,x⟩ := by
  induction s generalizing n with
  | zero => exact .one rfl
  | succ s ih =>
    rw [show n+(s+1) = n+1+s by omega]
    exact .next rfl (ih _)

def finish (b i : Nat) : State := ⟨.done,b,0,0,0,ones i⟩

theorem loop (b n i : Nat) (le : n ≤ b+1) :
    ∃ k, k ≤ n.log2*(42*b+12)+2 ∧
      Run step ⟨.half false,b,0,n,0,ones i⟩ k (finish b (n.log2*(37*b+5)+i)) := by
  obtain ⟨odd,r⟩ := pairs b n 0 (ones i)
  rw [Nat.zero_add] at r
  rw [Nat.log2_def n]
  split
  next h =>
    obtain ⟨k,small,body⟩ := loop b (n/2) (i+(37*b+5)) (by omega)
    have turn : Run step ⟨.half odd,b,0,0,n/2,ones i⟩ 1 ⟨.restore,b,0,0,n/2,ones i⟩ := by
      have pos : 0 < n/2 := by omega
      cases eq : n/2 with
      | zero => omega
      | succ => exact .one rfl
    have z := restore b 0 (n/2) (ones i)
    rw [Nat.zero_add] at z
    rw [Nat.succ_mul (n/2).log2,Nat.succ_mul (n/2).log2,show (n/2).log2*(37*b+5)+(37*b+5)+i =
      (n/2).log2*(37*b+5)+(i+(37*b+5)) by omega]
    refine ⟨_,?_,((((r.append turn).append z).append (extra _ _ _)).append body)⟩
    omega
  next h =>
    rw [show n/2 = 0 by omega] at r
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add]
    exact ⟨n+1,by omega,r.append (.one rfl)⟩
termination_by n
decreasing_by omega

def start (b : Nat) : State := ⟨.sweep true,b,0,0,0,[]⟩
def time (b : Nat) := 121*b+22+(b+1).log2*(42*b+12)

theorem generate (b : Nat) :
    ∃ k, k ≤ time b ∧ Span step cells (9+b+time b) (start b) k (finish b (total b)) := by
  obtain ⟨k,le,body⟩ := loop b (b+1) (118*b+17) (Nat.le_refl _)
  rw [expand]
  refine ⟨_,?_,((initial b).append body).span growth ?_⟩
  · unfold time; omega
  · simp only [cells,List.length_nil,time]; omega

end URMBitRun.Graph.Width

#print axioms URMBitRun.Graph.Width.loop
#print axioms URMBitRun.Graph.Width.generate
