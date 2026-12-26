import MathProofs.URMTreewidth.SignedOptimizer

/-!
# Recovering a signed optimum without changing the input graph

Test each selectable edge once, maintaining the target value. A failed
deletion stays necessary as the selectable set shrinks.
-/

namespace URMTreewidth

open Finset

variable {V : Type*} [LinearOrder V]

def pruneChoices (value : Finset (Sym2 V) → ℤ) (target : ℤ) :
    List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V)
  | [], A => A
  | e :: es, A =>
    pruneChoices value target es (if value (A.erase e) = target then A.erase e else A)

def recoverSigned (w : Sym2 V → ℤ) (td : NiceTD V) (es : List (Sym2 V)) :=
  let A := es.toFinset
  pruneChoices (signedOptimizer w td) (signedOptimizer w td A) es A

/-- Transition evaluations for the initial solve and the deletion probes.
This counts a table once per call, with no charge for list or set operations. -/
def recoveryWork (td : NiceTD V) : List (Sym2 V) → ℕ
  | [] => dpWork td
  | _ :: es => recoveryWork td es + dpWork td

theorem recoveryWork_eq (td : NiceTD V) (es : List (Sym2 V)) :
    recoveryWork td es = (es.length + 1) * dpWork td := by
  induction es with
  | nil => simp [recoveryWork]
  | cons e es ih => simp only [recoveryWork, ih, List.length_cons, Nat.add_mul, one_mul]

variable [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

private theorem prune_spec (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (k : ℤ) (es : List (Sym2 V)) (A : Finset (Sym2 V))
    (hk : signedOptimizer w td A = k) :
    let R := pruneChoices (signedOptimizer w td) k es A
    R ⊆ A ∧ signedOptimizer w td R = k ∧
      ∀ N ⊆ R, IsUniquelyRestricted G N → signedWeight w N = k →
        ∀ e ∈ es, e ∈ R → e ∈ N := by
  induction es generalizing A with
  | nil => exact ⟨Subset.rfl, hk, by simp⟩
  | cons e es ih =>
    simp only [pruneChoices]
    split
    next he =>
      obtain ⟨hs, hv, hn⟩ := ih _ he
      refine ⟨hs.trans (erase_subset _ _), hv, ?_⟩
      intro N hN hu hw f hf hR
      rcases List.mem_cons.mp hf with hf | hf
      · exact False.elim ((mem_erase.mp (hs hR)).1 hf)
      · exact hn N hN hu hw f hf hR
    next he =>
      obtain ⟨hs, hv, hn⟩ := ih A hk
      refine ⟨hs, hv, ?_⟩
      intro N hN hu hw f hf hR
      rcases List.mem_cons.mp hf with hf | hf
      · subst e
        by_contra hmiss
        apply he
        have hsub : N ⊆ A.erase f := by
          intro a ha
          exact mem_erase.mpr ⟨by rintro rfl; exact hmiss ha, hs (hN ha)⟩
        obtain ⟨P, hp, hpU, hpW⟩ := signedOptimizer_attained h w (A.erase f)
        exact le_antisymm
          (hpW.ge.trans ((signedWeight_le_optimizer h w hpU (hp.trans (erase_subset _ _))).trans hk.le))
          (hw.ge.trans (signedWeight_le_optimizer h w hu hsub))
      · exact hn N hN hu hw f hf hR

theorem recoverSigned_spec (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (es : List (Sym2 V)) :
    recoverSigned w td es ⊆ es.toFinset ∧ IsUniquelyRestricted G (recoverSigned w td es) ∧
    signedWeight w (recoverSigned w td es) = signedOptimizer w td es.toFinset ∧
    ∀ N ⊆ es.toFinset, IsUniquelyRestricted G N →
      signedWeight w N ≤ signedWeight w (recoverSigned w td es) := by
  obtain ⟨hs, hv, hn⟩ := prune_spec h w _ es es.toFinset rfl
  obtain ⟨N, hN, hu, hw⟩ := signedOptimizer_attained h w (recoverSigned w td es)
  have heq : recoverSigned w td es = N := by
    apply Subset.antisymm _ hN
    intro e he
    exact hn N hN hu (hw.trans hv) e (List.mem_toFinset.mp (hs he)) he
  have hval : signedWeight w (recoverSigned w td es) = signedOptimizer w td es.toFinset :=
    (congrArg (signedWeight w) heq).trans (hw.trans hv)
  refine ⟨hs, heq.symm ▸ hu, hval, ?_⟩
  intro P hp hU
  exact (signedWeight_le_optimizer h w hU hp).trans hval.ge

/-- Listing all introduced edges suffices, even if the list has duplicates. -/
theorem recoverSigned_optimal (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (es : List (Sym2 V)) (hall : es.toFinset = td.introEdges) :
    IsUniquelyRestricted G (recoverSigned w td es) ∧
    (∀ N, IsUniquelyRestricted G N → signedWeight w N ≤ signedWeight w (recoverSigned w td es)) ∧
    recoveryWork td es ≤ (es.length + 1) * (td.nodeCount * dpStepBound t) := by
  obtain ⟨_, hu, _, hmax⟩ := recoverSigned_spec h w es
  rw [recoveryWork_eq]
  refine ⟨hu, fun N hn => hmax N ?_ hn, Nat.mul_le_mul_left _ (dpWork_le h.1)⟩
  rw [hall]
  intro e he
  have hm := hn.1.1 e he
  rw [← h.2.2] at hm
  exact hm

end URMTreewidth
