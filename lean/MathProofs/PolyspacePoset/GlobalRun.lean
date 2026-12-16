import MathProofs.PolyspacePoset.LocalRun

/-! Account for pending siblings by their actual encoded lengths.
Each descent reserves space for just one new local expansion.
The time charge pays for all generated instructions, including
the ones discarded by tests. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n k room a d : ℕ} {p : Machine.Matrix n}

def Realizes (k room a d : ℕ) (x : Chunk p) :=
  ∀ (m : Memory) (t : Strip), Legal a x →
    (flatten x).length + t.length + d*stepSize n*wordRoom n k ≤ room →
    (x.exec (drive expand d) m).complete = true →
    Executes p k room (cells x + (x.exec (drive expand d) m).calls*stepSize n)
      (flatten x) t m (x.exec (drive expand d) m).out.mem

theorem call_step (cap : a + (d+1)*stepSize n ≤ k)
    (ih : ∀ x : Chunk p, Realizes k room (a+stepSize n) d x)
    (r : Request p) : Realizes k room a (d+1) (.ask r) := by
  intro m t g size ok
  obtain ⟨sr,er⟩ := small_step g.1
  have addr : r.base ≤ a := g.2
  rw [Nat.succ_mul] at cap
  have fr := flatten_room (er.more (b := k) (by omega)) (by omega)
  have fl := le_trans fr (Nat.mul_le_mul_right (wordRoom n k) sr)
  have b := ih (expand r) m t (er.more (by omega)) (by
    rw [Nat.succ_mul,Nat.add_mul] at size
    omega) ok
  have e := Within.prepend b (s := restrictTo k (flatten (.ask r) ++ t) m)
    (by change (_ ++ t).length ≤ room; rw [List.length_append]; omega)
    (by rw [flatten,fetch_step]; rfl)
  refine e.more ?_
  simp only [cells,Packet.exec,drive,Nat.add_mul,Nat.one_mul]
  omega

theorem realizes (cap : a+d*stepSize n ≤ k) (x : Chunk p) : Realizes k room a d x := by
  induction d generalizing x a with
  | zero | succ d ih =>
    induction x with
    | block c =>
      intro m t g size _
      simp only [cells,Packet.exec,flatten,Nat.zero_mul,Nat.add_zero]
      rw [flatten] at size
      exact local_run _ _ _ _ (le_trans g (by omega : a ≤ k)) (by omega)
    | ask r =>
      first
      | exact call_step cap (fun x => ih (by rw [Nat.succ_mul] at cap; omega) x) r
      | intro m t g size ok; simp [Packet.exec,drive] at ok
    | seq x y l r =>
      intro m t g size ok
      simp only [Packet.exec,Bool.and_eq_true] at ok
      simp only [flatten,List.length_append] at size
      have u := l m (flatten y ++ t) g.1 (by rw [List.length_append]; omega) ok.1
      have v := r _ t g.2 (by omega) ok.2
      have w := u.pair v (by simp only [List.length_append]; omega)
      refine Within.more w ?_
      simp only [Packet.exec,cells,Nat.add_mul]
      omega
    | branch i x y l r =>
      intro m t g size ok
      have h := g.1.trans_le (by omega : a ≤ k)
      have sz : (flatten (.branch i x y)).length + t.length ≤ room := by omega
      simp only [flatten,List.length_append] at size
      simp only [Packet.exec,cells] at ok ⊢
      cases e : m i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at ok ⊢
      · have u := r m t g.2.2 (by omega) ok
        refine Within.more (Within.prepend u ?_ ?_) (by omega)
        · change (_ ++ t).length ≤ room
          rwa [List.length_append]
        · rw [flatten,test_step h (aligned x) (aligned y),e,ite_eq_right (by decide)]
      · have u := l m t g.2.1 (by omega) ok
        refine Within.more (Within.prepend u ?_ ?_) (by omega)
        · change (_ ++ t).length ≤ room
          rwa [List.length_append]
        · rw [flatten,test_step h (aligned x) (aligned y),e,ite_eq_left rfl]

end PolyspacePoset.Store
