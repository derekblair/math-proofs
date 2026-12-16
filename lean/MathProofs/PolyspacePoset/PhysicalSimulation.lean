import MathProofs.PolyspacePoset.PhysicalSupply

/-! Each emitted symbol costs one move to install and one to
execute or discard. Pending siblings keep their actual tokens.
Only one additional block per active request is reserved. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n a k d : ℕ} {p : Machine.Matrix n}

def Sim (k a d : ℕ) (x : Chunk p) :=
  ∀ m, Legal a x → (x.exec (drive expand d) m).complete = true →
    Execute (supply p k) k (d*childRoom n k) (emit x)
      m (x.exec (drive expand d) m).out.mem
      ((x.exec (drive expand d) m).calls * (2*childRoom n k))

theorem sim_call (cap : a+(d+1)*stepSize n ≤ k)
    (ih : ∀ x : Chunk p, Sim k (a+stepSize n) d x)
    (r : Request p) : Sim k a (d+1) (.ask r) := by
  intro m g ok
  rw [Nat.succ_mul] at cap
  have addr : r.base ≤ a := g.2
  have fit : r.base+stepSize n ≤ k := by omega
  have v : (supply p k).valid (putTask r).reverse :=
    Or.inr ⟨r,g.1,fit,rfl⟩
  have sub := ih (expand r) m ((small_step g.1).2.more (by omega)) ok
  have run := invoke_exec v (child_issue r k) (child_fit g.1 fit) sub
  simp only [Packet.exec,drive,emit,Nat.add_mul,Nat.one_mul]
  rw [Nat.add_comm (d*childRoom n k)]
  exact run

theorem sim (cap : a+d*stepSize n ≤ k) (x : Chunk p) : Sim k a d x := by
  induction d generalizing x a with
  | zero | succ d ih =>
    induction x with
    | block c =>
      intro m g _
      simp only [Packet.exec,emit,Nat.zero_mul]
      exact exec_local (le_trans g (by omega : a ≤ k)) _
    | ask r =>
      first
      | exact sim_call cap (fun x => ih (by rw [Nat.succ_mul] at cap; omega) x) r
      | intro m g ok; simp [Packet.exec,drive] at ok
    | seq x y l r =>
      intro m g ok
      simp only [Packet.exec,Bool.and_eq_true,emit,Nat.add_mul _ _ (2*childRoom n k)] at ok ⊢
      exact (l m g.1 ok.1).append (r _ g.2 ok.2)
    | branch i x y l r =>
      intro m g ok
      have h := g.1.trans_le (by omega : a ≤ k)
      simp only [Packet.exec,emit] at ok ⊢
      cases e : m i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at ok ⊢
      · exact exec_false h e (balanced x) (r m g.2.2 ok)
      · exact exec_true h e (l m g.2.1 ok) (balanced y)

def totalRoom (n : ℕ) := dataLimit n+rootRoom n (dataLimit n)+maxDepth n*childRoom n (dataLimit n)+1

def start (n : ℕ) (m : Memory) := ready [.request] (dataBits (dataLimit n) m)

theorem physical_run (n : ℕ) (m : Memory) :
    let k := dataLimit n
    Path (supply (shape n) k) (totalRoom n)
      (1+(2*rootRoom n k+(stream n m).calls*(2*childRoom n k)))
      (start n m) (ready [] (dataBits k (stream n m).out.mem)) := by
  let p := shape n
  let k := dataLimit n
  have cap : n*n+rootSize n+maxDepth n*stepSize n ≤ k := Nat.le_add_right ..
  have h := sim cap (mainPacket p) m (small_root p).2 (stream_agrees n m).2.2
  have v : (supply p k).valid ([] : Strip).reverse := Or.inl rfl
  have j := invoke_exec v (root_issue p k) (root_fit (k := k) p (by omega)) h
  have bound : (invoke []).length+([] : Script).length+k+
      (rootRoom n k+maxDepth n*childRoom n k) ≤ totalRoom n := by
    unfold totalRoom k
    simp only [invoke_length,List.length_nil]
    omega
  exact j (totalRoom n) [] bound

end PolyspacePoset.Store.Physical
