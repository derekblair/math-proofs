import MathProofs.DyadicRank.MomentScatter
import MathProofs.DyadicRank.WalkRows

/-! Traverse the vertex IDs once. Each bin plus its unprocessed
summands stays equal to its target, even for a many-to-one map. -/
namespace DyadicRank.MomentScatter
open Arena (Word)
open Finset
variable {n : ℕ}

def pending (g : Fin n → Fin n) (v : Fin n → ℕ) (xs : List (Fin n)) (i : Fin n) :=
  ∑ x ∈ xs.toFinset, if g x = i then v x else 0

theorem pending_cons (g : Fin n → Fin n) (v : Fin n → ℕ) {x : Fin n} {xs : List (Fin n)}
    (hx : x ∉ xs) (i : Fin n) :
    pending g v (x :: xs) i = (if g x = i then v x else 0) + pending g v xs i := by
  have h : x ∉ xs.toFinset := fun e => hx (List.mem_toFinset.mp e)
  rw [pending,List.toFinset_cons,sum_insert h,pending]

theorem fold_spec (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ)
    (hb : ∀ i, total g v i < 2^b) (xs : List (Fin n)) :
    xs.Nodup → ∀ s : Bank n b, (∀ i, (s.1 i).val + pending g v xs i = total g v i) →
    (∀ i, ((xs.foldl (push b g v) s).1 i).val = total g v i) ∧
      (xs.foldl (push b g v) s).2 = s.2+xs.length*b := by
  induction xs with
  | nil =>
    intro _ s hs
    refine ⟨?_,by simp⟩
    intro i
    simpa [pending] using hs i
  | cons x xs ih =>
    intro hd s hs
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have ha := (hs (g x)).trans_lt (hb (g x))
    rw [pending_cons g v hx,ite_eq_left rfl,← Nat.add_assoc] at ha
    obtain ⟨he,hc⟩ := push_spec b g v s x ((Nat.le_add_right _ _).trans_lt ha)
    have hu (i : Fin n) : ((push b g v s x).1 i).val + pending g v xs i = total g v i := by
      rw [he,Nat.add_assoc,← pending_cons g v hx,hs]
    obtain ⟨hi,hj⟩ := ih ht (push b g v s x) hu
    rw [List.foldl_cons,List.length_cons]
    exact ⟨hi,hj.trans (by rw [hc,Nat.succ_mul]; omega)⟩

def zero (n b : ℕ) : Bank n b := (fun _ => ⟨0,by positivity⟩,0)

def collect (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ) : (Fin n → Word b) × ℕ :=
  (List.finRange n).foldl (push b g v) (zero n b)

theorem collect_bins (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ)
    (hb : ∀ i, total g v i < 2^b) :
    (∀ i, ((collect b g v).1 i).val = total g v i) ∧ (collect b g v).2 = n*b := by
  have hs (i : Fin n) : ((zero n b).1 i).val + pending g v (List.finRange n) i = total g v i := by
    simp only [zero,Nat.zero_add,pending,Sieve.Pinned.Discovery.ids,total,sum_filter]
  obtain ⟨he,hc⟩ := fold_spec b g v hb _ (List.nodup_finRange n) (zero n b) hs
  exact ⟨he,hc.trans (by rw [List.length_finRange]; exact Nat.zero_add _)⟩

theorem collect_spec (b : ℕ) (g : Fin n → Fin n) (v : Fin n → ℕ)
    (hv : (∑ x, v x) < 2^b) :
    (∀ i, ((collect b g v).1 i).val = total g v i) ∧ (collect b g v).2 = n*b :=
  collect_bins b g v (fun i => (total_le g v i).trans_lt hv)

end DyadicRank.MomentScatter
