import MathProofs.DyadicRank.StoredBitEmit

/-! Derive validity for the final files by extending the induction
hypothesis only off the live set. This also handles equal operands. -/
namespace DyadicRank.StoredBit.Heap
open StoredUniform
variable {K : Type} [CommRing K] {I S : Finset ℕ}
  {v d v' d' : ℕ → K} {rs : List (Record K)} {base : ℕ} {as : List (Op K)}

theorem differential_eq (r : Record K) (hx : v' r.x = v r.x) (hy : v' r.y = v r.y)
    (dx : d' r.x = d r.x) (dy : d' r.y = d r.y) :
    differential v' d' r = differential v d r := by
  unfold differential gains
  rw [hx, hy, dx, dy]

theorem extend_valid (h : Valid v d I rs S)
    (hv : ∀ i ∈ S, v' i = v i) (hd : ∀ i ∈ S, d' i = d i) : Valid v' d' I rs S := by
  induction h with
  | nil => exact .nil
  | @cons rs s r _ hx hy hj he ih =>
    have hv₀ : ∀ i ∈ s, v' i = v i := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hd₀ : ∀ i ∈ s, d' i = d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    refine .cons (ih hv₀ hd₀) hx hy hj ?_
    rw [hd _ (Finset.mem_insert_self _ _), he]
    exact (differential_eq r (hv₀ _ hx) (hv₀ _ hy) (hd₀ _ hx) (hd₀ _ hy)).symm

theorem emit_valid (h : Ready base v I as) (d : ℕ → K) :
    Valid (emit base v as).val (tangent base v d as) I (records base v as) (live base v I as) := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    rw [Ready] at h
    have hj := fresh h.1 a
    have ne : ∀ i ∈ live base v I as, i ≠ dest a (emit base v as) :=
      fun i hi e => hj (e ▸ hi)
    have hv : ∀ i ∈ live base v I as, (emit base v (a :: as)).val i = (emit base v as).val i :=
      fun i hi => Function.update_of_ne (ne i hi) _ _
    have hd : ∀ i ∈ live base v I as, tangent base v d (a :: as) i = tangent base v d as i :=
      fun i hi => Function.update_of_ne (ne i hi) _ _
    rw [records, live]
    refine Valid.cons (extend_valid (ih h.1) hv hd) h.2.1 h.2.2 hj ?_
    refine Eq.trans ?_ (differential_eq _ (hv _ h.2.1) (hv _ h.2.2)
      (hd _ h.2.1) (hd _ h.2.2)).symm
    simp only [tangent, record, Function.update_self]

theorem input_unchanged (h : Ready base v I as) (d : ℕ → K) {i : ℕ} (hi : i ∈ I) :
    i ∈ live base v I as ∧ (emit base v as).val i = v i ∧ tangent base v d as i = d i := by
  induction as with
  | nil => exact ⟨hi, rfl, rfl⟩
  | cons a as ih =>
    rw [Ready] at h
    obtain ⟨hm, hv, hd⟩ := ih h.1
    have ne : i ≠ dest a (emit base v as) := fun e => fresh h.1 a (e ▸ hm)
    exact ⟨Finset.mem_insert_of_mem hm, (Function.update_of_ne ne _ _).trans hv,
      (Function.update_of_ne ne _ _).trans hd⟩

end DyadicRank.StoredBit.Heap
