import MathProofs.SparseEditRootedTraces.Complexity

/-! Uniform bounds. All coefficients below depend only on degree, edit
budgets, the short threshold and the multiplier of the output horizon.
In particular they do not depend on the cardinality of the input. -/
namespace SparseEdit
open Finset
noncomputable section
universe u
variable {V : Type*} [LinearOrder V] [Fintype V]

def extra (d k M t : ℕ) := (labelBits M + d + k + t + 1)^2

def rate (d k M P t L : ℕ) := allowance d k M P L (extra d k M t)

structure Result (G : Graph V) (r : V) (H d k M t P L visits : ℕ)
    (bs : List (Graph V)) : Prop extends Certified G r H d k M bs where
  screen : visits ≤ Fintype.card V * P
  bits : bill G r H d k M visits (extra d k M t) bs ≤
    Fintype.card V * (labelBits (Fintype.card V))^6 * rate d k M P t L
  words : ∀ B ∈ bs, ∀ x : V, ∀ h < H, Fits (wordSize (d+k) k H) (cached G B r x h)

theorem finish {G : Graph V} {r : V} {H d k M m t P L visits : ℕ} {bs : List (Graph V)}
    (hg : Bounded G d) (hc : Certified G r H d k m bs) (hm : m ≤ M)
    (hv : visits ≤ Fintype.card V * P) (hh : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H d k M t P L visits bs := by
  have hc' : Certified G r H d k M bs :=
    ⟨hc.exactCounts,hc.candidates.trans hm,hc.edits,hc.probes,
      work_bound hg hc.edits (hc.candidates.trans hm) r H⟩
  exact ⟨hc',hv,bill_bound hc' hv hh _,fun _ h x _ ht => cached_fits hg (hc.edits _ h) ht r x⟩

/-- The same N works for every finite labelled graph and every allowed
horizon. A is any requested constant factor of improvement over n squared. -/
theorem uniform_gain (d k M t P L A : ℕ) :
    ∃ N, ∀ {V : Type u} [LinearOrder V] [Fintype V] {G : Graph V} {r : V} {H visits : ℕ} {bs : List (Graph V)},
      N ≤ Fintype.card V → Result G r H d k M t P L visits bs →
      A * bill G r H d k M visits (extra d k M t) bs < (Fintype.card V)^2 := by
  obtain ⟨N,hN⟩ := subquadratic (rate d k M P t L) A
  refine ⟨N, ?_⟩
  intro V _ _ G r H visits bs hn hc
  exact (Nat.mul_le_mul_left _ hc.bits).trans_lt (hN _ hn)

def pureList (G : Graph V) (r : V) (K : ℕ) :=
  (range (K+1)).toList.flatMap fun j => restore G r true j ++ restore G r false j

def pureCap (K : ℕ) := ∑ j ∈ range (K+1), (cap j + cap j)

theorem pureList_size (G : Graph V) (r : V) (K : ℕ) :
    (pureList G r K).length ≤ pureCap K := by
  let f := fun j => restore G r true j ++ restore G r false j
  have h (l : List ℕ) : (l.flatMap f).length ≤ (l.map (fun j => cap j + cap j)).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ ih
      unfold f
      rw [List.length_append]
      exact Nat.add_le_add (restore_size ..) (restore_size ..)
  refine (h (range (K+1)).toList).trans (le_of_eq ?_)
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.toList, Multiset.coe_toList]
  rfl

/-- Both the sign and the number of pure edits may be unknown. -/
theorem pure_fast {G B : Graph V} {d K H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G d) (hb : Transitive B)
    (ho : B ⊆ G ∨ G ⊆ B) (hk : (changes G B).card ≤ K)
    (hh : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H d K (pureCap K) 0 0 L 0 (pureList G r K) := by
  have hm : B ∈ pureList G r K := by
    refine List.mem_flatMap.mpr ⟨(changes G B).card, mem_toList.mpr (mem_range.mpr
      (Nat.lt_succ_of_le hk)), List.mem_append.mpr ?_⟩
    rcases ho with h | h
    · exact Or.inl (restore_mem r (ins := true) h hg hs hb)
    · exact Or.inr (restore_mem r (ins := false) h hg hs hb)
  have he : ∀ X ∈ pureList G r K, (changes G X).card ≤ K := by
    intro X hx
    obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
    have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_toList.mp hj))
    rcases List.mem_append.mp hx with h | h <;> exact (restore_distance h).trans_le hj'
  exact finish hd (certify hd hb hm (pureList_size ..) he r H) le_rfl (by simp) hh

def localCap (D k t : ℕ) := 2*k*volume D (t/2)*(D+1)

theorem modal_fast {G B : Graph V} {D i j a H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card = i) (hj : (B \ G).card = j)
    (hp : ModalPromise G B a r) (hh : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (i+j) ((localCap D (i+j) a).choose i * cap j) a
      (modalFactor D a) L (modalVisits G a) (complete G r j (shortlist (visible G a) i)) := by
  have h : (changes G B).card ≤ i+j := (card_union_le ..).trans (by rw [hi,hj])
  have hu : (visible G a).card ≤ localCap D (i+j) a := (visible_size hp hg hb hD hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)))
  exact finish hd (modal_trace r H hg hs hd hb hi hj hp)
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hu)) (modal_bound hD hd a) hh

theorem dependent_fast {G B : Graph V} {D i j s H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card = i) (hj : (B \ G).card = j)
    (hpos : 0 < i) (ht : 1 ≤ s) (hh : High B s) (hw : ∀ e ∈ G \ B, Detour G s e)
    (hH : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (i+j) (s * (localCap D i s - 1).choose (i-1) * cap j) s
      (breadth D s) L (scan G s) (complete G r j (anchored G s i)) := by
  have hu : (short G s).card ≤ localCap D i s := by
    rw [← hi]; exact short_size hD hd hg hh
  exact finish hd (dependent_trace r H hg hs hd hb hi hj hpos ht hh hw)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _
      (Nat.sub_le_sub_right hu 1)))) (scan_bound hD hd hg s) hH

theorem independent_fast {G B : Graph V} {D i j s H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card = i) (hj : (B \ G).card = j)
    (ht : 1 ≤ s) (hh : High B s) (hw : Independent G B s)
    (hH : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (i+j) (s^i * cap j) s (i * s^i * breadth D s) L
      (treeVisits s i G) (complete G r j (search s i G)) :=
  finish hd (independent_trace r H hg hs hd hb hi hj ht hh hw) le_rfl (tree_bound hD hd hg ht i) hH

end
end SparseEdit
