import MathProofs.SparseEditRootedTraces.Results

/-! Mixed edits with upper bounds only. Pool all proposals before running
a single tournament. A wrong guess of the counts need not have any correct
entry, so separately solving each guess would not justify picking one. -/
namespace SparseEdit
open Finset
noncomputable section

def gather {α : Type*} (K : ℕ) (f : ℕ → List α) := (range (K+1)).toList.flatMap f

def total (K : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (K+1), f i

theorem gather_size {α : Type*} {K : ℕ} {f : ℕ → List α} {m : ℕ → ℕ}
    (h : ∀ i, (f i).length ≤ m i) : (gather K f).length ≤ total K m := by
  have h' (l : List ℕ) : (l.flatMap f).length ≤ (l.map m).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h i) ih
  refine (h' (range (K+1)).toList).trans (le_of_eq ?_)
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.toList, Multiset.coe_toList]
  rfl

theorem gather_iff {α : Type*} {K : ℕ} {f : ℕ → List α} {x : α} :
    x ∈ gather K f ↔ ∃ i ≤ K, x ∈ f i := by
  simp [gather, Nat.lt_succ_iff]

variable {V : Type*} [LinearOrder V] [Fintype V]

def pool (G : Graph V) (r : V) (I J : ℕ) (l : ℕ → List (Graph V)) :=
  gather J fun j => complete G r j (gather I l)

theorem pool_trace {G B : Graph V} {d I J : ℕ} (r : V) (H : ℕ)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G d) (hb : Transitive B)
    (hi : (G \ B).card ≤ I) (hj : (B \ G).card ≤ J)
    {l : ℕ → List (Graph V)} {m : ℕ → ℕ}
    (hl : G \ B ∈ l (G \ B).card) (hc : ∀ i, (l i).length ≤ m i)
    (hw : ∀ i, ∀ F ∈ l i, F.card ≤ i) :
    Certified G r H d (I+J) (total I m * total J cap) (pool G r I J l) := by
  apply certify hd hb
  · exact gather_iff.mpr ⟨_,hj,complete_mem r hg hs hb (gather_iff.mpr ⟨_,hi,hl⟩)⟩
  · rw [show total I m * total J cap = total J (fun j => total I m * cap j) by
      unfold total; rw [Finset.mul_sum]]
    exact gather_size (f := fun j => complete G r j (gather I l))
      (fun _ => (complete_size ..).trans (Nat.mul_le_mul_right _ (gather_size hc)))
  · intro A ha
    obtain ⟨j,hj,ha⟩ := gather_iff.mp ha
    refine (complete_distance (i := I) ?_ ha).trans (Nat.add_le_add_left hj _)
    intro F hf
    obtain ⟨i,hi,hf⟩ := gather_iff.mp hf
    exact (hw i F hf).trans hi

def tagged (G : Graph V) (s : ℕ) : ℕ → List (Graph V)
  | 0 => [∅]
  | i+1 => anchored G s (i+1)

def trials (s q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => s * (q-1).choose i

theorem bounded_dependent {G B : Graph V} {D I J s H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card ≤ I) (hj : (B \ G).card ≤ J)
    (ht : 1 ≤ s) (hh : High B s) (hw : ∀ e ∈ G \ B, Detour G s e)
    (hH : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (I+J) (total I (trials s (localCap D I s)) * total J cap) s
      (breadth D s) L (scan G s) (pool G r I J (tagged G s)) := by
  have hu : (short G s).card ≤ localCap D I s := (short_size hD hd hg hh).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)))
  apply finish hd _ le_rfl (scan_bound hD hd hg s) hH
  apply pool_trace r H hg hs hd hb hi hj
  · cases h : (G \ B).card with
    | zero => simp [tagged,card_eq_zero.mp h]
    | succ i =>
      have hn := card_pos.mp (show 0 < (G \ B).card by omega)
      rw [tagged, ← h]
      exact anchored_mem ht hh hn hw
  · intro i
    cases i with
    | zero => simp [tagged,trials]
    | succ i =>
      exact (anchored_size G ht (i+1)).trans
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hu 1)))
  · intro i
    cases i with
    | zero => simp [tagged]
    | succ i => exact anchored_width G s (Nat.succ_pos i)

theorem bounded_modal {G B : Graph V} {D I J a H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card ≤ I) (hj : (B \ G).card ≤ J)
    (hp : ModalPromise G B a r) (hh : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (I+J) (total I (localCap D (I+J) a).choose * total J cap) a
      (modalFactor D a) L (modalVisits G a) (pool G r I J (shortlist (visible G a))) := by
  have h : (changes G B).card ≤ I+J := (card_union_le ..).trans (Nat.add_le_add hi hj)
  have hu : (visible G a).card ≤ localCap D (I+J) a := (visible_size hp hg hb hD hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)))
  exact finish hd (pool_trace r H hg hs hd hb hi hj (shortlist_mem (visible_covers hp))
    (fun i => (shortlist_size _ i).trans_le (Nat.choose_le_choose i hu))
    (shortlist_width _)) le_rfl (modal_bound hD hd a) hh

theorem bounded_independent {G B : Graph V} {D I J s H L : ℕ} (r : V)
    (hg : Simple G) (hs : Simple B) (hd : Bounded G (D+1)) (hb : Transitive B)
    (hD : 2 ≤ D) (hi : (G \ B).card ≤ I) (hj : (B \ G).card ≤ J)
    (ht : 1 ≤ s) (hh : High B s) (hw : Independent G B s)
    (hH : H ≤ L * labelBits (Fintype.card V)) :
    Result G r H (D+1) (I+J) (total I (fun i => s^i) * total J cap) s
      (total I fun i => i * s^i * breadth D s) L (total I fun i => treeVisits s i G)
      (pool G r I J fun i => search s i G) := by
  refine finish hd (pool_trace r H hg hs hd hb hi hj (l := fun i => search s i G)
    (m := fun i => s^i) (search_mem ht hh hw rfl) (search_size G ht)
    (search_width G s)) le_rfl ?_ hH
  rw [total,total, Finset.mul_sum]
  exact sum_le_sum (fun i _ => tree_bound hD hd hg ht i)

end
end SparseEdit
