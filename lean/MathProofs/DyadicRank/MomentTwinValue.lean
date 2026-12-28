import MathProofs.DyadicRank.MomentTwinMask

/-! For a fixed tuple only its own key contributes. The resulting
polynomial identity also holds over every dual coefficient ring. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Tape.Formula Sieve.Pinned
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R]
variable {P : Plan n} {N : Fin n → List (Fin n)}

theorem Plan.Sound.mid_eq (h : P.Sound N) (z : Role p × Fin n → R) (x y a : Fin n)
    (hx : a ≠ x) (hy : a ≠ y) (i : Fin p) :
    value z (P.mid p (P.key x y) i a) = if a ∈ allowed N x y then z (.inr i,a) else 0 := by
  have hm : (P.arc (P.left x) a && P.arc a (P.right y)) = true ↔ a ∈ allowed N x y := by
    rw [Bool.and_eq_true,h.1 x a hx,h.2 y a hy,mem_allowed]
    exact ⟨fun u => ⟨hx,hy,u⟩,fun u => u.2.2⟩
  by_cases ha : a ∈ allowed N x y
  · simp only [Plan.mid,Plan.key,ite_eq_left (hm.mpr ha),ite_eq_left ha,value]
  · have hno : (P.arc (P.left x) a && P.arc a (P.right y)) ≠ true := fun e => ha (hm.mp e)
    simp only [Plan.mid,Plan.key,ite_eq_right hno,ite_eq_right ha,value,Int.cast_zero]

theorem Plan.Sound.on_key (h : P.Sound N) (z : Role p × Fin n → R)
    (x y : Fin n) (f : Fin p → Fin n) :
    P.piece z (P.key x y) x y f = term N z x y f := by
  by_cases hs : Separate x y f
  · have ha (i : Fin p) := h.mid_eq z x y (f i) (hs.2.2 i).1 (hs.2.2 i).2 i
    rw [Plan.piece,contribution,ite_eq_left hs,term,ite_eq_left hs.1]
    by_cases hf : ∀ i, f i ∈ allowed N x y
    · rw [ite_eq_left (And.intro hs.2.1 hf)]
      have he (i : Fin p) : value z (P.mid p (P.key x y) i (f i)) = z (.inr i,f i) :=
        (ha i).trans (ite_eq_left (hf i))
      simp only [he]
      simp [Plan.first,Plan.last,Plan.key,value]
    · obtain ⟨i,hi⟩ := not_forall.mp hf
      have hz : value z (P.mid p (P.key x y) i (f i)) = 0 := (ha i).trans (ite_eq_right hi)
      have hbad : ¬ (Function.Injective f ∧ ∀ j, f j ∈ allowed N x y) := fun hu => hi (hu.2 i)
      have hprod : (∏ j, value z (P.mid p (P.key x y) j (f j))) = 0 :=
        prod_eq_zero (mem_univ i) hz
      rw [ite_eq_right hbad,hprod,mul_zero]
  · rw [Plan.piece,contribution,ite_eq_right hs,term]
    split
    · rename_i hxy
      symm
      exact ite_eq_right fun hf => hs ⟨hxy,hf.1,fun i =>
        ⟨((mem_allowed N x y _).mp (hf.2 i)).1,((mem_allowed N x y _).mp (hf.2 i)).2.1⟩⟩
    · rfl

theorem Plan.Sound.value_eq (h : P.Sound N) (z : Role p × Fin n → R) :
    value z (gather P.jobs (P.part p)) = value z (circuit N p) := by
  rw [value_gather,value_circuit]
  have hv (t : Pair n) : value z (P.part p t) =
      ∑ x, ∑ y, ∑ f : Fin p → Fin n, P.piece z t x y f :=
    inject_rows z (P.first p t) (P.last p t) (P.mid p t)
  simp_rw [hv]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single_of_mem (P.key x y) (P.mem_jobs x y)
    (fun t _ ht => P.off_key z t x y f ht)]
  exact h.on_key z x y f

theorem Plan.Sound.all_eq (h : P.Sound N) (z : Role p × Fin n → R) :
    ((gather P.jobs (P.part p)).all z).1 = ((circuit N p).all z).1 := by
  funext i
  rw [Tape.Formula.all_eq,Tape.Formula.all_eq,h.value_eq]

end DyadicRank.MomentTwin
