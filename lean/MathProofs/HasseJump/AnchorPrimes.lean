import MathProofs.HasseTreedepth.Hardness

/-! # Selecting distinct primes by scanning a bounded interval

The upper limit is inclusive. An existence bound on the interval
suffices to get a deterministic list without receiving any witnesses.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

def scan (D B : ℕ) :=
  (List.range (B+1)).filter fun p => isPrimeB p && decide (D < p)

theorem mem_scan (D B p : ℕ) :
    p ∈ scan D B ↔ p.Prime ∧ D < p ∧ p ≤ B := by
  simp only [scan,List.mem_filter,List.mem_range,Bool.and_eq_true,isPrimeB_iff,
    decide_eq_true_eq,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem scan_nodup (D B : ℕ) : (scan D B).Nodup := List.nodup_range.filter _

theorem scan_length {D B k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (lo : ∀ i, D < p i) (hi : ∀ i, p i ≤ B) :
    k ≤ (scan D B).length := by
  let f : Fin k → ↥((scan D B).toFinset) := fun i =>
    ⟨p i,List.mem_toFinset.mpr ((mem_scan D B _).mpr ⟨hp i,lo i,hi i⟩)⟩
  have h : Function.Injective f := fun _ _ eq => inj (congrArg Subtype.val eq)
  simpa only [Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup (scan_nodup D B)]
    using Fintype.card_le_of_injective f h

def selected (k D : ℕ) (i : Fin k) := (scan D (2^k*D)).getD i.val 0

theorem selected_spec {k D : ℕ} (enough : k ≤ (scan D (2^k*D)).length) :
    (∀ i, (selected k D i).Prime) ∧ Function.Injective (selected k D) ∧
    (∀ i, D < selected k D i) ∧ (∀ i, selected k D i ≤ 2^k*D) := by
  let xs := scan D (2^k*D)
  let atIndex : Fin k → Fin xs.length := fun i => ⟨i.val,lt_of_lt_of_le i.isLt enough⟩
  have eq (i : Fin k) : selected k D i = xs.get (atIndex i) :=
    List.getD_eq_getElem xs 0 (atIndex i).isLt
  have ok (i : Fin k) := (mem_scan D (2^k*D) (selected k D i)).mp
    (by rw [eq]; exact List.get_mem xs (atIndex i))
  refine ⟨fun i => (ok i).1,?_,fun i => (ok i).2.1,fun i => (ok i).2.2⟩
  intro i j h
  rw [eq i,eq j] at h
  have same : atIndex i = atIndex j := (scan_nodup D (2^k*D)).get_inj_iff.mp h
  exact Fin.ext (congrArg Fin.val same)

theorem pts_scan {M : CostModel} : PTS M fun x : ℕ × ℕ => scan x.1 x.2 := by
  have test : PT M fun q : ℕ × ℕ => isPrimeB q.2 && decide (q.1 < q.2) :=
    PT.and (PTS.snd.comp (PTS.of_bool pt_isPrimeB)).1 (PTS.lt PTS.fst PTS.snd)
  exact (PTS.fst.pair (PTS.range' (PTS.snd.add (PTS.const 1)))).comp (PTS.filter test)

end HasseJump.AnchorOrder
