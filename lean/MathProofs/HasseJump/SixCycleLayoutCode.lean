import MathProofs.HasseJump.SixCycleIntervals
import MathProofs.HasseJump.SixCycleReduction

/-! # Reading the interval sweep from the six-cycle matrix numbering

The number of a private vertex determines the position of its source arc.
Only the two endpoints of that arc are needed to recover its start time.
-/

namespace HasseJump

def Intervals.pull {V W K : Type} (A : Intervals V K) (e : W ≃ V) : Intervals W K where
  lo v := A.lo (e v)
  hi v := A.hi (e v)
  key v := A.key (e v)
  nonempty v := A.nonempty (e v)
  separate _ _ h g eq := e.injective (A.separate _ _ h g eq)

namespace SixCycle
open HasseTreedepth

variable {K : Type}

/-- Colour zero is retired. The four private colours follow the two copies
of each of the k source colours. -/
def pigment (k : ℕ) (f : K → ℕ) : Option (Keys K) → ℕ
  | none => 0
  | some (.inl (a,b)) => 1 + 2 * f a + b.toNat
  | some (.inr (a,b)) => 1 + 2 * k + 2 * a.toNat + b.toNat

theorem pigment_lt {k : ℕ} {f : K → ℕ} (bound : ∀ a, f a < k)
    (i : Option (Keys K)) : pigment k f i < 2*k+5 := by
  rcases i with _ | (⟨a,b⟩ | ⟨a,b⟩)
  · rw [pigment]; omega
  · rw [pigment]
    have := bound a
    have := Bool.toNat_le b
    omega
  · rw [pigment]
    have := Bool.toNat_le a
    have := Bool.toNat_le b
    omega

theorem pigment_injective {k : ℕ} {f : K → ℕ} (bound : ∀ a, f a < k)
    (inj : Function.Injective f) : Function.Injective (pigment k f) := by
  rintro (_ | (⟨a,b⟩ | ⟨a,b⟩)) (_ | (⟨c,d⟩ | ⟨c,d⟩)) h <;>
    simp only [pigment] at h
  · rfl
  · omega
  · omega
  · omega
  · have hb := Bool.toNat_le b
    have hd := Bool.toNat_le d
    have ac := inj (show f a = f c by omega)
    have bits : b.toNat = d.toNat := by omega
    have bd : b = d := by cases d <;> simpa using bits
    rw [ac,bd]
  · have := bound a
    have := Bool.toNat_le b
    omega
  · omega
  · have := bound c
    have := Bool.toNat_le d
    omega
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [Bool.toNat_false,Bool.toNat_true] at h <;> first | rfl | omega

def startCode (lo : ℕ → ℕ) (r : Raw) (v : ℕ) :=
  let i := v / 2
  let k := (i - r.1) / 2
  let e := r.2.getD k (0,0)
  bif decide (i < r.1) then lo i * (r.2.length+1)
  else max (lo e.1) (lo e.2) * (r.2.length+1) + k

/-- End of the last block for an old vertex. Private vertices have
singleton intervals, so the start already gives their end. -/
def stopCode (lo hi : ℕ → ℕ) (r : Raw) (v : ℕ) :=
  bif decide (v/2 < r.1) then hi (v/2) * (r.2.length+1) + r.2.length
  else startCode lo r v

def colourCode (k : ℕ) (name : ℕ → ℕ) (n v : ℕ) :=
  let i := v / 2
  bif decide (i < n) then 1 + 2 * name i + v%2
  else 1 + 2 * k + 2 * ((i-n)%2) + v%2

namespace Instance

variable (x : Instance) (A : Intervals (Fin x.n) K)

def arcIndex : ↥x.graph.arcs ↪ Fin x.edges.length where
  toFun e := ⟨x.position e,x.position_lt e⟩
  inj' := fun _ _ h => x.position_injective (congrArg Fin.val h)

noncomputable def windows : Intervals (Fin x.target.N) (Keys K) :=
  (layout x.graph A x.arcIndex).pull x.numbering.symm

theorem windows_support (h : A.Supports x.graph.underlying.Adj) :
    (x.windows A).Supports x.target.rel :=
  fun i j e => layout_rel x.graph A x.arcIndex h _ _ ((x.rel_target i j).mp e)

/-- A path need only be written through the block of the last source start. -/
theorem window_start_le {m : ℕ} (early : ∀ u, A.lo u ≤ m) (v : Fin x.target.N) :
    (x.windows A).lo v ≤ m*(x.edges.length+1) + x.edges.length := by
  obtain ⟨⟨i,b⟩,rfl⟩ := x.numbering.surjective v
  change beginTime x.graph A x.arcIndex (x.numbering.symm (x.numbering (i,b))).1 ≤ _
  rw [Equiv.symm_apply_apply]
  rcases i with u | ⟨e,c⟩
  · exact (Nat.mul_le_mul_right (x.edges.length+1) (early u)).trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add (Nat.mul_le_mul_right (x.edges.length+1)
      (max_le (early e.val.1) (early e.val.2))) (x.position_lt e).le

theorem target_cover (i j : Fin x.target.N) : x.target.rel i j ↔ Covers x.target.rel i j :=
  (x.rel_target i j).trans ((covers_lift (cross x.graph)).symm.trans
    (covers_comap x.numbering.symm x.rel_target).symm)

private theorem halves (z : Vertex x.graph) :
    (x.numbering z).val / 2 = x.slot z.1 ∧ (x.numbering z).val % 2 = z.2.toNat := by
  change (2*x.slot z.1 + z.2.toNat) / 2 = _ ∧ (2*x.slot z.1 + z.2.toNat) % 2 = _
  have := Bool.toNat_le z.2
  omega

theorem startCode_eq (lo : ℕ → ℕ) (ok : ∀ v : Fin x.n, lo v.val = A.lo v)
    (v : Fin x.target.N) : startCode lo x.raw v.val = (x.windows A).lo v := by
  obtain ⟨⟨i,b⟩,rfl⟩ := x.numbering.surjective v
  change startCode lo x.raw _ =
    beginTime x.graph A x.arcIndex (x.numbering.symm (x.numbering (i,b))).1
  have len : x.raw.2.length = x.edges.length := List.length_map _
  dsimp only [startCode]
  rw [(x.halves (i,b)).1,Equiv.symm_apply_apply,len,show x.raw.1 = x.n from rfl]
  rcases i with u | ⟨e,a⟩
  · have lt : x.slot (.inl u) < x.n := u.isLt
    rw [decide_eq_true lt,Bool.cond_true,show x.slot (.inl u) = u.val from rfl,ok] <;> rfl
  · have ge : ¬ x.slot (.inr (e,a)) < x.n := by rw [slot]; omega
    have pos : (x.slot (.inr (e,a)) - x.n) / 2 = x.position e := by
      rw [slot]
      have := Bool.toNat_le a
      omega
    rw [decide_eq_false ge,Bool.cond_false,pos,x.edge_at e,ok e.val.1,ok e.val.2] <;> rfl

theorem stopCode_eq (lo hi : ℕ → ℕ) (begins : ∀ v : Fin x.n, lo v.val = A.lo v)
    (ends : ∀ v : Fin x.n, hi v.val = A.hi v)
    (v : Fin x.target.N) : stopCode lo hi x.raw v.val = (x.windows A).hi v := by
  rw [stopCode,x.startCode_eq A lo begins v]
  obtain ⟨⟨i,b⟩,rfl⟩ := x.numbering.surjective v
  have len : x.raw.2.length = x.edges.length := List.length_map _
  rw [(x.halves (i,b)).1,len,show x.raw.1 = x.n from rfl]
  change (bif decide (x.slot i < x.n) then hi (x.slot i) * (x.edges.length+1) + x.edges.length
    else beginTime x.graph A x.arcIndex (x.numbering.symm (x.numbering (i,b))).1) =
    endTime x.graph A x.arcIndex (x.numbering.symm (x.numbering (i,b))).1
  rw [Equiv.symm_apply_apply]
  rcases i with u | ⟨e,a⟩
  · rw [show x.slot (.inl u) = u.val from rfl,decide_eq_true u.isLt,Bool.cond_true,ends] <;> rfl
  · have ge : ¬ x.slot (.inr (e,a)) < x.n := by rw [slot]; omega
    rw [decide_eq_false ge,Bool.cond_false] <;> rfl

theorem colourCode_eq (k : ℕ) (f : K → ℕ) (name : ℕ → ℕ)
    (ok : ∀ v : Fin x.n, name v.val = f (A.key v)) (v : Fin x.target.N) :
    colourCode k name x.n v.val = pigment k f (some ((x.windows A).key v)) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := x.numbering.surjective v
  change colourCode k name x.n _ =
    pigment k f (some (tag x.graph A (x.numbering.symm (x.numbering (i,b)))))
  dsimp only [colourCode]
  rw [(x.halves (i,b)).1,(x.halves (i,b)).2,Equiv.symm_apply_apply]
  rcases i with u | ⟨e,a⟩
  · have lt : x.slot (.inl u) < x.n := u.isLt
    rw [decide_eq_true lt,Bool.cond_true,show x.slot (.inl u) = u.val from rfl,ok] <;> rfl
  · have ge : ¬ x.slot (.inr (e,a)) < x.n := by rw [slot]; omega
    have bit : (x.slot (.inr (e,a)) - x.n) % 2 = a.toNat := by
      rw [slot]
      have := Bool.toNat_le a
      omega
    rw [decide_eq_false ge,Bool.cond_false,bit] <;> rfl

end Instance
end SixCycle
end HasseJump
