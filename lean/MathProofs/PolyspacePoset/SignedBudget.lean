import MathProofs.PolyspacePoset.SignedDeposit

/-! The pending stack and accumulator have polynomial bit
size at every visit. Charge one expansion or one deposit plus
the cost of the requested interval at its original rate. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

def queueSpace (n : ℕ) := 4*((5*n+1)*(signedSize n+2))+digits (precision n)

theorem queue_space : Poly queueSpace :=
  ((Poly.const 4).mul ((((Poly.const 5).mul .var).add (.const 1)).mul
    (signed_size.add (.const 2)))).add digits_at_precision

variable {s : Sample} {l : List (Signed s)}

theorem Stacked.space (h : Stacked l) (v : Word (precision s.n)) :
    4*(queued l).length+(bits v).length ≤ queueSpace s.n := by
  rw [bits_length]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.length.trans (Nat.mul_le_mul_right _ h.count)))
    le_rfl

inductive Visits (s : Sample) : List (Signed s) → Word (precision s.n) → ℕ →
    Word (precision s.n) → Prop where
  | halt (a : Word (precision s.n)) : Visits s [] a 0 a
  | visit {p : Signed s} {l : List (Signed s)} {a v : Word (precision s.n)} {t : ℕ} :
      Stacked (p::l) → Visits s (p.children++l) (p.next a) t v → Visits s (p::l) a (p.charge+t) v

theorem visits_complete (h : Stacked l) (a : Word (precision s.n)) :
    ∃ t ≤ (forest l).cost.time,
      Visits s l a t (a+↑(forest l).out) := by
  suffices q : ∀ k, (forest l).cost.time ≤ k → ∃ t ≤ (forest l).cost.time,
      Visits s l a t (a+↑(forest l).out) from q _ le_rfl
  intro k
  induction k generalizing l a with
  | zero =>
    intro z
    cases l <;> simp [forest,serial,together,unit] at z
  | succ k ih =>
    intro z
    cases l with
    | nil =>
      simp only [forest,serial,Int.cast_zero,add_zero]
      exact ⟨0,Nat.zero_le _,.halt _⟩
    | cons p l =>
      have b := visit_charge p l
      have pos : 0 < p.charge := by unfold Signed.charge; split <;> omega
      obtain ⟨t,g,v⟩ := ih h.step (p.next a) (by omega)
      rw [visit_value] at v
      exact ⟨_,(Nat.add_le_add_left g _).trans b,.visit h v⟩

theorem signed_budget (s : Sample) (h : select (points s) ≠ .A) :
    ∃ t, Visits s [opening s] 0 t (wordRoute s.n (selectedParts s).1 (residual s)).out ∧
      (t : ℚ) ≤ Volume.allowance s.n * target^s.n+2 := by
  obtain ⟨t,g,v⟩ := visits_complete (stack_open s) 0
  have b := chosen_time (distinct_points s)
  rw [branchTime,ite_eq_right h,points_size] at b
  simp only [forest,serial,add_zero,zero_add] at v
  rw [← opening_value]
  refine ⟨t,v,?_⟩
  change ((route s.n (selectedParts s).1 (residual s)).cost.time : ℚ) ≤ _ at b
  rw [← opening_job s] at b
  change ((opening s).job.cost.time : ℚ) ≤ Volume.allowance s.n * target^s.n at b
  have e : t ≤ (opening s).job.cost.time+2 := by
    simp only [forest,serial,together,reuse,unit] at g
    omega
  apply (Nat.cast_le.mpr e).trans
  push_cast
  exact add_le_add_left b _

end PolyspacePoset.Store.Physical.Builder
