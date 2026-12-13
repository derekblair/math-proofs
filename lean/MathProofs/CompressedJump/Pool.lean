import MathProofs.CompressedJump.Private

/-! # One candidate per type suffices to find the greatest private successor -/
namespace CompressedJump.Scheduler
open Priority Batch
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def nextIn (L : α → Nat) (x : Label α) (c : α) : Label α :=
  label c ((if c = letter x then OrderDual.ofDual (ofLex x).2 else L c) - 1)

variable {w : List α} {L : α → Nat} {x y z : Label α} {r : Label α → Nat}
    {sig : Label α → List Nat}

theorem next_spec (fit : Fits L w) (hx : x ∈ number w) (hz : z ∈ number w) (lt : x < z) :
    nextIn L x (letter z) ∈ number w ∧ x < nextIn L x (letter z) ∧ nextIn L x (letter z) ≤ z := by
  obtain ⟨a,i,rfl⟩ := all_labels x
  obtain ⟨c,j,rfl⟩ := all_labels z
  have hi := (mem_number _ _ _).mp hx
  have hj := (mem_number _ _ _).mp hz
  simp only [nextIn,letter,label,ofLex_toLex,OrderDual.ofDual_toDual]
  rcases Prod.Lex.lt_iff.mp lt with ac | ⟨eq,lt⟩
  · change a < c at ac
    simp only [ac.ne',ite_false,← fit.2]
    exact ⟨(mem_number _ _ _).mpr (by omega),Prod.Lex.lt_iff.mpr (.inl ac),
      Prod.Lex.le_iff'.mpr ⟨le_rfl,fun _ => (show j ≤ w.count c - 1 by omega)⟩⟩
  · change a = c at eq
    change j < i at lt
    subst c
    simp only [ite_true]
    exact ⟨(mem_number _ _ _).mpr (by omega),
      Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(show i - 1 < i by omega)⟩),
      Prod.Lex.le_iff'.mpr ⟨le_rfl,fun _ => (show j ≤ i - 1 by omega)⟩⟩

variable [DecidableLT (Label α)] (types : List α)

/-- Keep only valid labels above x and outside the strict upper set of y. -/
def pool (L : α → Nat) (x y : Label α) :=
  (types.map (nextIn L x)).filter fun z =>
    decide (OrderDual.ofDual (ofLex z).2 < L (letter z) ∧ x < z ∧ ¬ y < z)

theorem pool_mem (fit : Fits L w) (z : Label α) :
    z ∈ pool types L x y ↔ z ∈ types.map (nextIn L x) ∧ Exclusive (number w) x y z := by
  obtain ⟨a,i,rfl⟩ := all_labels z
  rw [pool,List.mem_filter,decide_eq_true_eq,Exclusive,mem_number,fit.2]
  rfl

theorem winner (all : ∀ a, a ∈ types) (fit : Fits L w) (s : Sequential r (number w) sig)
    (hx : x ∈ number w) (y : Label α) (le : Label α → Label α → Bool)
    (ok : ∀ a b, Exclusive (number w) x y a → Exclusive (number w) x y b →
      (le a b = true ↔ r a ≤ r b)) :
    Winner r (Exclusive (number w) x y) (best le (pool types L x y)) := by
  have rep (z) (hz : Exclusive (number w) x y z) :
      ∃ v ∈ pool types L x y, r z ≤ r v := by
    obtain ⟨m,lt,l⟩ := next_spec fit hx hz.1 hz.2.1
    refine ⟨_,(pool_mem types fit _).mpr ⟨List.mem_map_of_mem (all (letter z)),
      m,lt,fun h => hz.2.2 (h.trans_le l)⟩,?_⟩
    rcases l.eq_or_lt with e | lt
    · rw [e]
    · exact (s.reverse _ m _ hz.1 lt).le
  have res := best_spec (xs := pool types L x y) (le := le) (r := r) (fun a ha b hb =>
    ok _ _ ((pool_mem types fit _).mp ha).2 ((pool_mem types fit _).mp hb).2)
  cases e : best le (pool types L x y) <;> rw [e,Winner] at res
  · intro z hz; obtain ⟨v,m,_⟩ := rep z hz; exact res v m
  · refine ⟨((pool_mem types fit _).mp res.1).2,fun z hz => ?_⟩
    obtain ⟨v,m,l⟩ := rep z hz
    exact l.trans (res.2 v m)

end CompressedJump.Scheduler
