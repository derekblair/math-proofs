import MathProofs.DyadicRank.StoredBuildTuples
import MathProofs.DyadicRank.StoredBuildBank

/-! List-driven sums and products. An empty product emits one gate. -/
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula Tape.Ram
open Sieve.Pinned.Discovery (ids)
variable {I V K : Type} [CommRing K] {m : ℕ}

def addAll (f : Fin m → Formula I) := collect f (List.finRange m)

theorem addAll_eq (v : I → K) (f : Fin m → Formula I) :
    value v (addAll f) = ∑ i, value v (f i) := by
  rw [addAll,value_collect,← List.sum_toFinset _ (List.nodup_finRange m),ids]

def multiply (f : V → Formula I) : List V → Formula I
  | [] => .lit 1
  | i :: l => node true (multiply f l) (f i)

def mulAll (f : Fin m → Formula I) := multiply f (List.finRange m)

theorem mulAll_eq (v : I → K) (f : Fin m → Formula I) :
    value v (mulAll f) = ∏ i, value v (f i) := by
  have h (l : List (Fin m)) : value v (multiply f l) = (l.map fun i => value v (f i)).prod := by
    induction l with
    | nil => simp [multiply,value]
    | cons i l ih => simp [multiply,value,ih,mul_comm]
  rw [mulAll,h,← List.prod_toFinset _ (List.nodup_finRange m),ids]

def Small (d : ℕ) (f : Formula I) := SimpleFormula f ∧ f.size ≤ d

theorem collect_small {d : ℕ} (f : V → Formula I) (l : List V) (hf : ∀ i, Small d (f i)) :
    Small (1+l.length*(d+1)) (collect f l) := by
  induction l with
  | nil => exact ⟨Or.inl rfl,by simp [collect,size]⟩
  | cons i l ih =>
    refine ⟨⟨ih.1,(hf i).1⟩,?_⟩
    rw [collect,size,List.length_cons,Nat.succ_mul]
    have h := ih.2
    have hi := (hf i).2
    omega

theorem addAll_small {d : ℕ} (f : Fin m → Formula I) (hf : ∀ i, Small d (f i)) :
    Small (1+m*(d+1)) (addAll f) := by
  simpa only [List.length_finRange,addAll] using collect_small f (List.finRange m) hf

theorem mulAll_small {d : ℕ} (f : Fin m → Formula I) (hf : ∀ i, Small d (f i)) :
    Small (1+m*(d+1)) (mulAll f) := by
  have h (l : List (Fin m)) : Small (1+l.length*(d+1)) (multiply f l) := by
    induction l with
    | nil => exact ⟨Or.inr (Or.inl rfl),by simp [multiply,size]⟩
    | cons i l ih =>
      refine ⟨⟨ih.1,(hf i).1⟩,?_⟩
      rw [multiply,size,List.length_cons,Nat.succ_mul]
      have h := ih.2
      have hi := (hf i).2
      omega
  simpa only [List.length_finRange,mulAll] using h (List.finRange m)

theorem Small.times {d e : ℕ} {a b : Formula I} (ha : Small d a) (hb : Small e b) :
    Small (d+e+1) (node true a b) :=
  ⟨⟨ha.1,hb.1⟩,Nat.succ_le_succ (Nat.add_le_add ha.2 hb.2)⟩

end DyadicRank.StoredBuild
