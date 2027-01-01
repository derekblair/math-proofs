import MathProofs.DyadicRank.StoredFastLoopLayout
import MathProofs.DyadicRank.StoredFastLoopTransfers

/-! Every request of the sorted pass fits the contiguous layout.
The key pointer advances by the size of the run. The record pointer
advances only at successful pivots. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access

def site : Action → Site
  | .rd u | .wr u => u

def Safe (a m : ℕ) (us : List Action) := ∀ u ∈ us, Fits a m (site u)

variable {a m i j k r p : ℕ} {us vs : List Action}

theorem together (hu : Safe a m us) (hv : Safe a m vs) : Safe a m (us ++ vs) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hu x) (hv x)

theorem each {α : Type} {l : List α} {f : α → List Action}
    (h : ∀ x ∈ l, Safe a m (f x)) : Safe a m (l.flatMap f) := by
  intro u hu
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hu
  exact h x hx u he

theorem square_index (hi : i < a) (hj : j < a) : i*a+j < a*a := by
  have h := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at h
  omega

theorem save_safe (hr : r < a) (hi : i < a) : Safe a m (save a r i) := by
  have h := Nat.mul_le_mul_right (a+1) hr
  rw [Nat.succ_mul] at h
  refine together (together ?_ (each ?_)) (each ?_)
  · simp [Safe,site,Fits,hi,hr]
  · intro y hy
    have hy' := List.mem_range.mp hy
    simp [Safe,site,Fits,square_index hi hy']
    omega
  · intro x hx
    apply each
    intro y hy
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    simp [Safe,site,Fits,square_index hx' hy',hx']
    omega

theorem seek_safe (hk : k ≤ a) : Safe a m (seek k) := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact (List.mem_range.mp hi).trans_le hk

theorem hits_safe {c : List ℕ} (hc : p + c.length ≤ m) : Safe a m (hits a p c) := by
  apply each
  rintro ⟨k,i⟩ hi
  have ht := (List.mem_zipIdx hi).2.1
  have hk : p+i < m := by omega
  refine together ?_ (each ?_)
  · simp [Safe,site,Fits,hk]
  · intro x hx
    have h := List.mem_range.mp hx
    have hy := Nat.mod_lt k (Nat.zero_lt_of_lt h)
    simp [Safe,site,Fits,h,square_index h hy]

theorem load_safe {c : List ℕ} {cs : List (List ℕ)}
    (hc : p + c.length + cs.flatten.length ≤ m) (hn : c ≠ [])
    (ht : ∀ d ∈ cs, d ≠ []) : Safe a m (load a p c cs) := by
  have hh : p < m := by have := List.length_pos_iff.mpr hn; omega
  refine together (together (together ?_ ?_) (hits_safe (by omega))) ?_
  · simp [Safe,site,Fits,hh]
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mp hi
  · cases cs with
    | nil => simp [Safe]
    | cons d ds =>
      have := List.length_pos_iff.mpr (ht d List.mem_cons_self)
      rw [List.flatten_cons,List.length_append] at hc
      simp [Safe,site,Fits]
      omega

theorem trace_safe (q : ℕ) (xs : List ℕ) (cs : List (List ℕ)) (b : Array ℕ)
    (hc : p + cs.flatten.length ≤ m) (hn : ∀ c ∈ cs, c ≠ [])
    (hr : r + (drive q xs cs b).result.kept.length ≤ xs.length) :
    Safe xs.length m (trace q xs.length cs b p r) := by
  induction cs generalizing p r b with
  | nil => simp [trace,Safe]
  | cons c cs ih =>
    rw [List.flatten_cons,List.length_append,← Nat.add_assoc] at hc
    have ht : ∀ d ∈ cs, d ≠ [] := fun d h => hn d (List.mem_cons_of_mem _ h)
    have hl := load_safe (a := xs.length) hc (hn c List.mem_cons_self) ht
    simp only [trace]
    simp only [drive] at hr
    split
    next hf =>
      simp only [hf] at hr
      exact together (together hl (seek_safe (le_refl _))) (ih _ hc ht hr)
    next i hf =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [hf,List.length_cons,clear_eq] at hr
      refine together (together (together hl (seek_safe hi)) (save_safe (by omega) hi))
        (ih _ hc ht ?_)
      omega

theorem traffic_safe {q : ℕ} [Fact q.Prime] {xs : List ℕ} {N : Rows} (t : Shore)
    (hd : xs.Nodup) (hn : simple N xs) :
    Safe xs.length (keys N t xs).length (traffic q N t xs) := by
  apply trace_safe
  · rw [Nat.zero_add,columns,(runs_spec ..).1,List.length_mergeSort]
  · exact fun _ h => (column_perm h).1
  · rw [Nat.zero_add]
    change (batch q N t xs).result.kept.length ≤ xs.length
    rw [batch_eq hd hn]
    obtain ⟨⟨ys,h⟩,_⟩ := scan_spec q xs (columns xs.length (keys N t xs)) (identity xs.length) xs
    have he := h.length_eq
    rw [List.length_append] at he
    omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access
