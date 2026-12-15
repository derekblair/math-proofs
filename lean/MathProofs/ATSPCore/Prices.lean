import MathProofs.ATSPCore.Totals

/-! Bounds on signed scores of subproblems and the dual labels of the
actual matching instance. All estimates allow missing table entries. -/
noncomputable section
namespace ATSPCore
open Finset Word
open scoped Classical
variable {V I Q : Type} {b : ℤ}

def Bounded (N : Network V I) (b : ℤ) :=
  0 ≤ b ∧ ∀ x y, |N.price x y| ≤ b ∧
    ∀ i, |N.F x i| ≤ b ∧ |N.K i y| ≤ b

variable {N : Network V I}

lemma best_attains {α : Type} {S : Finset α} {f : α → Option ℤ} {c : ℤ}
    (h : best S f = some c) : ∃ v ∈ S, f v = some c := by
  obtain ⟨v,hv,z,e,le⟩ := (le_best S f c).mp ⟨c,h,le_rfl⟩
  obtain ⟨r,hr,lt⟩ := (le_best S f z).mpr ⟨v,hv,z,e,le_rfl⟩
  have he := Option.some.inj (h.symm.trans hr)
  exact ⟨v,hv,e.trans (congrArg some (le_antisymm le (he.trans_le lt)))⟩

lemma charge_bound (h : Bounded N b) (x y : V) (o : Option I) :
    |N.charge x y o| ≤ 2*b := by
  cases o with
  | none =>
    rw [Network.charge]
    exact (h.2 x y).1.trans (by have := h.1; omega)
  | some i =>
    obtain ⟨a,c⟩ := (h.2 x y).2 i
    rw [Network.charge,two_mul]
    exact (abs_add_le ..).trans (add_le_add a c)

theorem edge_bound [Fintype I] (h : Bounded N b) (P : Parts V) (A : Finset I)
    (H : Finset V) (r : V → Option I) (t : V → V) :
    Hungarian.Priced P.R P.U (edgeCost N P A H r t) (2*b) := by
  intro x _ y _
  unfold Hungarian.cost
  cases e : edgeCost N P A H r t x y with
  | none => simpa using (show 0 ≤ 2*b by have := h.1; omega)
  | some z =>
    obtain ⟨o,_,eq⟩ := best_attains e
    split at eq
    · obtain rfl := Option.some.inj eq
      exact charge_bound h x y o
    contradiction

def StepBound (w : Step V Q) (b : ℤ) :=
  ∀ x v y c, w x v y = some c → |c| ≤ b

lemma run_bound {w : Step V Q} (h : StepBound w b) {l : List V} {x y : Q} {c : ℤ}
    (run : Run w l x y c) : |c| ≤ l.length*b := by
  induction l generalizing x c with
  | nil =>
    obtain ⟨_,rfl⟩ := run
    simp
  | cons v l ih =>
    obtain ⟨z,i,j,e,r,rfl⟩ := run
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * b)]
    exact (abs_add_le ..).trans (add_le_add (h _ _ _ _ e) (ih r))

theorem word_bound [Fintype Q] {w : Step V Q} (h : StepBound w b)
    {S : Finset V} {k : ℕ} {x y : Q} {c : ℤ} (size : S.card ≤ 2^k)
    (a : Stream.word w k S x y = some c) : |c| ≤ S.card*b := by
  rw [Stream.word_eq] at a
  have exactness := fun z => Word.correct w k S x y z size
  obtain ⟨l,z,o,r,le⟩ := (exactness c).mp ⟨c,a,le_rfl⟩
  obtain ⟨t,e,lt⟩ := (exactness z).mpr ⟨l,z,o,r,le_rfl⟩
  have eq := le_antisymm le ((Option.some.inj (a.symm.trans e)).trans_le lt)
  rw [← eq,← order_length o]
  exact run_bound h r

theorem packing_bound {es : List V} {Q : Finset V} (h : Bounded N b)
    (T : Finset V) (B : Finset (V × V)) :
    StepBound (Packing.step (es := es) (Q := Q) N T B) b := by
  intro x v y c e
  unfold Packing.step at e
  split at e
  · contradiction
  split at e
  · obtain rfl := Option.some.inj e
    exact (h.2 _ _).1
  contradiction

theorem assignment_bound [Fintype I] (h : Bounded N b) (P : Parts V) (A : Finset I)
    (H : Finset V) (r : V → Option I) (t : V → V) {a : Hungarian.Plan V}
    (e : Hungarian.build (edgeCost N P A H r t) P.U P.R.toList = some a) :
    Hungarian.Within P.R P.U a.d
      (4^(P.R.card*(P.U.card+1))*((P.U.card+1:ℤ)*(2*b))) := by
  simpa only [length_toList] using Hungarian.build_bound (edge_bound h P A H r t)
    (by have := h.1; omega) (nodup_toList _) (by simp) e

theorem tour_bound [Fintype V] {w : V → V → ℤ} {a : Option ℤ} {z : ℤ}
    (h : ∀ x y, x ≠ y → |w x y| ≤ b) [Nontrivial V] (opt : Minimum w a) (hz : a = some z) :
    |z| ≤ Fintype.card V*b := by
  obtain ⟨c,e,⟨σ,ht,eq⟩,_⟩ := opt
  rw [← Option.some.inj (e.symm.trans hz),← eq,tourCost]
  calc
    _ ≤ ∑ x, |w x (σ x)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x : V, b := sum_le_sum fun x _ => h _ _ (ht.no_loop x).symm
    _ = _ := by simp

end ATSPCore
