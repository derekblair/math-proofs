import MathProofs.TropicalTSP.Construct

/-! Tightness for every nonnegative price vector. Correctness on either
finite input domain suffices for the lower bound. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical
variable {V : Type}

def DirectedMetric (w : Weight V) : Prop :=
  (∀ i, w (i,i) = 0) ∧ (∀ i j : V, i ≠ j → 0 < w (i,j)) ∧
  ∀ i j k, w (i,k) ≤ w (i,j) + w (j,k)

def zeroDiag (w : Weight V) : Weight V := fun e => if e.1 = e.2 then 0 else w e

lemma metric_weights {w : Weight V} (h : Tree.Triple 2 w) :
    Tree.Triple 2 (zeroDiag w) ∧ DirectedMetric (zeroDiag w) := by
  have hb (i j : V) (hn : i ≠ j) : 2 ≤ zeroDiag w (i,j) ∧ zeroDiag w (i,j) ≤ 4 := by
    simp only [zeroDiag,ite_eq_right hn]
    rcases h (i,j) hn with e|e|e <;> rw [e] <;> norm_num
  have he (i : V) : zeroDiag w (i,i) = 0 := by simp [zeroDiag]
  refine ⟨fun e hn => by simpa only [zeroDiag,ite_eq_right hn] using h e hn,
    he,fun i j hn => lt_of_lt_of_le (by norm_num) (hb i j hn).1,?_⟩
  intro i j k
  by_cases hij : i = j
  · subst j
    rw [he,zero_add]
  by_cases hjk : j = k
  · subst k
    rw [he,add_zero]
  by_cases hik : i = k
  · rw [hik,he]
    linarith [(hb i j hij).1,(hb j k hjk).1,show zeroDiag w (i,j) = zeroDiag w (k,j) by rw [hik]]
  linarith [(hb i j hij).1,(hb j k hjk).1,(hb i k hik).2]

lemma Tree.diag (f : Tree V) (w : Weight V) : f.eval (zeroDiag w) = f.eval w := by
  induction f with
  | var e he => simp [eval,zeroDiag,he]
  | const => rfl
  | plus _ _ a b | best _ _ a b => simp [eval,a,b]

/-- Any one of the three correctness promises is enough. -/
def Correct (P : Family V) (f : Tree V) :=
  f.Solves P ∨ Tree.Tests 0 f P ∨
    ∀ w, Tree.Triple 2 w → DirectedMetric w → Optimal P w (f.eval w)

lemma test_domain {P : Family V} {f g : Tree V} (hs : g.Solves P) (h : Correct P f) :
    ∃ k, Tree.Tests k f P := by
  rcases h with h|h|h
  · exact ⟨0,fun w _ => h w⟩
  · exact ⟨0,h⟩
  refine ⟨2,fun w hw => ?_⟩
  obtain ⟨a,b⟩ := metric_weights hw
  obtain ⟨⟨x,hx,ex⟩,fx⟩ := h _ a b
  obtain ⟨⟨y,hy,ey⟩,gy⟩ := hs (zeroDiag w)
  have e := le_antisymm ((fx y hy).trans_eq ey) ((gy x hx).trans_eq ex)
  rw [Tree.diag,Tree.diag] at e
  rw [e]
  exact hs w

structure Exact (P : Family V) (d : ℕ) : Prop where
  attain : ∀ r : Prices, ∃ f : Tree V, f.Pure ∧ f.Solves P ∧ f.cost r = K r d - r.c
  bound : ∀ (r : Prices) (f : Tree V), Correct P f → K r d - r.c ≤ f.cost r
  size : ∃ f : Tree V, f.Pure ∧ f.Solves P ∧ (f.leaves : ℝ) = H d ∧ (f.gates : ℝ) = H d - 1
  minimal : ∀ f : Tree V, Correct P f → H d ≤ f.leaves ∧ H d - 1 ≤ f.gates

theorem exact_routes {s t : V} {S : Finset V} (hs : s ∉ S) (ht : t ∉ S)
    (valid : S = ∅ → s ≠ t) : Exact (routes s t S) (S.card+1) := by
  have attain (r : Prices) : ∃ f : Tree V, f.Pure ∧ f.Solves (routes s t S) ∧
      f.cost r = K r (S.card+1) - r.c := by
    obtain ⟨f,a,b,c⟩ := construct r hs ht valid
    exact ⟨f,a,b,eq_sub_iff_add_eq.mpr c⟩
  obtain ⟨g,a,b,c⟩ := attain unitPrice
  have bound (r : Prices) (f : Tree V) (hf : Correct (routes s t S) f) :
      K r (S.card+1) - r.c ≤ f.cost r := by
    obtain ⟨_,h⟩ := test_domain b hf
    exact Tree.lower r (capacity hs ht) (routes_uniform hs t) (by simp [routes_card hs])
      (Nat.succ_pos _) h
  have he : (g.leaves : ℝ) = H (S.card+1) := by simpa [leaf_cost,H,show unitPrice.c = 0 from rfl] using c
  refine ⟨attain,bound,⟨g,a,b,he,?_⟩,?_⟩
  · rw [← he,(g.gate_count.2 a),Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  intro f hf
  have l : H (S.card+1) ≤ f.leaves := by simpa [leaf_cost,H,show unitPrice.c = 0 from rfl] using bound unitPrice f hf
  refine ⟨l,sub_le_iff_le_add.mpr (l.trans ?_)⟩
  exact_mod_cast f.gate_count.1

variable [Fintype V]

def tours (s : V) := routes s s (univ.erase s)
def paths (s t : V) := routes s t ((univ.erase s).erase t)

theorem cycle (s : V) (hd : 2 ≤ Fintype.card V) : Exact (tours s) (Fintype.card V) := by
  have he : (univ.erase s).card + 1 = Fintype.card V := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  have h := exact_routes (notMem_erase s univ) (notMem_erase s univ)
    (fun h => by rw [h,card_empty] at he; omega)
  rwa [he] at h

theorem path (s t : V) (h : s ≠ t) : Exact (paths s t) (Fintype.card V - 1) := by
  have ht : t ∈ univ.erase s := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  have hs : s ∉ (univ.erase s).erase t := fun m => notMem_erase s univ (mem_erase.mp m).2
  have he := card_pos.mpr (show (univ.erase s).Nonempty from ⟨t,ht⟩)
  have hn : ((univ.erase s).erase t).card + 1 = Fintype.card V - 1 := by
    rw [card_erase_of_mem ht,Nat.sub_add_cancel he,card_erase_of_mem (mem_univ _),card_univ]
  have e := exact_routes hs (notMem_erase t _) (fun _ => h)
  rwa [hn] at e

end TSP
