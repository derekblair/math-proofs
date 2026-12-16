import HasseCoreOracle

/-! Type numbers by scans of a core order. A vertex in the order has its
position as type number. Any other vertex has the number of its endpoint
pair: the lower endpoint is one more than the last position below the
vertex, and the back endpoint is the order's length minus the first
position above it. Each of the three numbers is one scan that records one
more than the last position of a hit: the position and the lower endpoint
scan the order forward, the back endpoint scans it backward. Counting the
type numbers of all vertices gives the evaluator's tally. -/
namespace HasseCounting.Stack.Census
open HasseVertexCoverFPT

section Scan

variable {α β : Type*}

/-- One more than the last position of a hit, or `acc` without hits.
Positions start at `p`. -/
def lowScan (hit : α → Bool) : List α → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | a :: l, p, acc => lowScan hit l (p+1) (if hit a then p+1 else acc)

theorem lowScan_map (hit : β → Bool) (f : α → β) (l : List α) (p acc : ℕ) :
    lowScan hit (l.map f) p acc = lowScan (hit ∘ f) l p acc := by
  induction l generalizing p acc with
  | nil => rfl
  | cons a l ih => exact ih _ _

theorem lowScan_le (hit : α → Bool) (l : List α) {p acc : ℕ} (h : acc ≤ p) (j : ℕ) :
    lowScan hit l p acc ≤ j ↔ acc ≤ j ∧ ∀ q (hq : q < l.length), hit l[q] = true → p+q+1 ≤ j := by
  induction l generalizing p acc with
  | nil => simp [lowScan]
  | cons a l ih =>
    rw [lowScan,ih (by split <;> omega)]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨by split at h1 <;> omega,fun q hq hh => ?_⟩
      cases q with
      | zero =>
        simp only [List.getElem_cons_zero] at hh
        simp only [hh,ite_true] at h1
        omega
      | succ q =>
        have := h2 q (by simpa using hq) (by simpa using hh)
        omega
    · rintro ⟨h1,h2⟩
      refine ⟨?_,fun q hq hh => by
        have := h2 (q+1) (by simpa using hq) (by simpa using hh)
        omega⟩
      split
      · have := h2 0 (by simp) (by simpa)
        omega
      · exact h1

theorem lowScan_none (hit : α → Bool) (l : List α) {p acc : ℕ} (h : ∀ y ∈ l, hit y = false) :
    lowScan hit l p acc = acc := by
  induction l generalizing p acc with
  | nil => rfl
  | cons a l ih =>
    simp only [lowScan,h a (by simp),Bool.false_eq_true,ite_false]
    exact ih fun y hy => h y (by simp [hy])

/-- On a list without repetitions, the lower scan for equality is one more than
the position, or zero for an absent entry. -/
theorem lowScan_idxOf [DecidableEq α] {x : α} (l : List α) (p : ℕ) (hl : l.Nodup) :
    lowScan (fun y => decide (y = x)) l p 0 = if x ∈ l then p + l.idxOf x + 1 else 0 := by
  induction l generalizing p with
  | nil => simp [lowScan]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    by_cases e : a = x
    · rw [e] at hl ⊢
      have h0 : lowScan (fun y => decide (y = x)) l (p+1) (p+1) = p+1 :=
        lowScan_none _ _ fun y hy => decide_eq_false fun e' => hl.1 (by rw [← e']; exact hy)
      simp [lowScan,h0]
    · have h0 : lowScan (fun y => decide (y = x)) (a :: l) p 0 =
          lowScan (fun y => decide (y = x)) l (p+1) 0 := by simp [lowScan,e]
      rw [h0,ih (p+1) hl.2,List.idxOf_cons_ne _ e]
      by_cases hx : x ∈ l
      · simp only [hx,List.mem_cons,or_true,ite_true]
        omega
      · simp [hx,Ne.symm e]

theorem lowScan_lt (hit : α → Bool) (l : List α) {p acc : ℕ} (h : acc ≤ p) :
    lowScan hit l p acc ≤ p + l.length := by
  rw [lowScan_le hit l h]
  exact ⟨by omega,fun q hq _ => by omega⟩

theorem lowScan_append (hit : α → Bool) (l₁ l₂ : List α) (p acc : ℕ) :
    lowScan hit (l₁ ++ l₂) p acc = lowScan hit l₂ (p + l₁.length) (lowScan hit l₁ p acc) := by
  induction l₁ generalizing p acc with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append,lowScan,ih,List.length_cons]
    congr 1
    omega

/-- Scanning backward, one more than the last position of a hit is the
length minus the first position of a hit going forward. -/
theorem lowScan_reverse (hit : α → Bool) (l : List α) :
    lowScan hit l.reverse 0 0 = l.length - l.findIdx hit := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,lowScan_append,ih,List.length_reverse,List.findIdx_cons,
      List.length_cons]
    cases ha : hit a with
    | true => simp [lowScan,ha]
    | false =>
      simp only [lowScan,ha,Bool.false_eq_true,ite_false]
      omega

end Scan

section Types

variable {V : Type} [DecidableEq V] [PartialOrder V] [DecidableLT V]

theorem lower_eq_scan {o : List V} (ho : o.Nodup) (x : V) :
    lower o x = lowScan (fun y => decide (y < x)) o 0 0 := by
  refine eq_of_forall_ge_iff fun j => ?_
  rw [lower_le,lowScan_le _ _ le_rfl]
  constructor
  · intro h
    refine ⟨Nat.zero_le _,fun q hq hh => ?_⟩
    have := h o[q] (List.getElem_mem hq) (by simpa using hh)
    simpa [HasseFixedCoreCount.coreRank,ho.idxOf_getElem] using this
  · rintro ⟨-,h⟩ y hy hyx
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hy
    have := h q hq (by simpa using hyx)
    simpa [HasseFixedCoreCount.coreRank,ho.idxOf_getElem] using this

theorem back_eq_scan {o : List V} (ho : o.Nodup) (x : V) :
    back o x = lowScan (fun y => decide (x < y)) o.reverse 0 0 := by
  rw [lowScan_reverse]
  apply le_antisymm
  · refine Finset.sup_le fun y hy => ?_
    simp only [Finset.mem_filter,List.mem_toFinset] at hy
    have hi : o.findIdx (fun y => decide (x < y)) ≤ o.idxOf y := by
      by_contra hlt
      have hl : o.idxOf y < o.length := List.idxOf_lt_length_iff.mpr hy.1
      have := List.not_of_lt_findIdx (p := fun y => decide (x < y)) (Nat.lt_of_not_le hlt)
      rw [List.getElem_idxOf hl] at this
      simp [hy.2] at this
    omega
  · by_cases hf : o.findIdx (fun y => decide (x < y)) < o.length
    · have hm := List.findIdx_getElem (w := hf)
      have hmem : o[o.findIdx (fun y => decide (x < y))] ∈ o.toFinset.filter (x < ·) := by
        simp only [Finset.mem_filter,List.mem_toFinset]
        exact ⟨List.getElem_mem _,by simpa using hm⟩
      have := Finset.le_sup (f := fun y => o.length - o.idxOf y) hmem
      simp only [ho.idxOf_getElem] at this
      exact this
    · have : o.findIdx (fun y => decide (x < y)) = o.length :=
        le_antisymm List.findIdx_le_length (Nat.le_of_not_lt hf)
      rw [this,Nat.sub_self]
      exact Nat.zero_le _

/-- The number of the type of `x` relative to the order `c`. -/
def typeNum (c : List V) (x : V) : ℕ :=
  if x ∈ c then c.idxOf x else c.length + (back c x + (c.length+1) * lower c x)

theorem typeNum_kind (c : List V) (x : V) :
    typeNum c x = (Exec.number _ (Exec.kind c x)).val := by
  unfold Exec.kind
  rw [Exec.code_rank]
  by_cases hx : x ∈ c
  · simp [typeNum,index,hx]
  · simp [typeNum,index,hx,finProdFinEquiv_apply_val]

theorem typeNum_lt (c : List V) (x : V) : typeNum c x < types c.length := by
  rw [typeNum_kind]
  exact Fin.isLt _

/-- Assemble a type number from the three scans of an order of length `m`. -/
def typeVal (m e b l : ℕ) : ℕ := if e = 0 then m + (b + (m+1) * l) else e - 1

/-- The type number from the three scans, as the census computes it on stacks. -/
theorem typeNum_scans {o : List V} (ho : o.Nodup) (x : V) :
    typeNum o x = typeVal o.length (lowScan (fun y => decide (y = x)) o 0 0)
      (lowScan (fun y => decide (x < y)) o.reverse 0 0)
      (lowScan (fun y => decide (y < x)) o 0 0) := by
  unfold typeVal
  rw [lowScan_idxOf o 0 ho]
  by_cases hx : x ∈ o
  · simp [typeNum,hx]
  · simp [typeNum,hx,back_eq_scan ho,lower_eq_scan ho]

/-- Count the type numbers of the vertices `xs` in a list of `T` entries. -/
def census (c : List V) (T : ℕ) (xs : List V) : List ℕ :=
  xs.foldl (fun L x => bump L (typeNum c x)) (List.replicate T 0)

theorem foldl_bump_length (c : List V) (xs : List V) (L : List ℕ) :
    (xs.foldl (fun L x => bump L (typeNum c x)) L).length = L.length := by
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,length_bump]

theorem length_census (c : List V) (T : ℕ) (xs : List V) : (census c T xs).length = T := by
  rw [census,foldl_bump_length,List.length_replicate]

theorem getElem_foldl_bump (c : List V) (xs : List V) (L : List ℕ) (r : ℕ)
    (hr : r < (xs.foldl (fun L x => bump L (typeNum c x)) L).length) :
    (xs.foldl (fun L x => bump L (typeNum c x)) L)[r] =
      L[r]'(by rwa [foldl_bump_length] at hr) + xs.countP (fun x => typeNum c x = r) := by
  induction xs generalizing L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih,getElem_bump,List.countP_cons]
    by_cases e : typeNum c x = r <;> simp [e]
    omega

theorem getElem_census (c : List V) (T : ℕ) (xs : List V) (r : ℕ) (hr : r < (census c T xs).length) :
    (census c T xs)[r] = xs.countP (fun x => typeNum c x = r) :=
  (getElem_foldl_bump c xs (List.replicate T 0) r hr).trans (by simp)

end Types

section Tally

/-- All vertices of the input in label order. -/
def vertices (I : Input) : List (Vertex I) := (List.finRange I.n).map (labels I)

theorem vertices_nodup (I : Input) : (vertices I).Nodup :=
  (List.nodup_finRange I.n).map (labels I).injective

theorem mem_vertices {I : Input} (x : Vertex I) : x ∈ vertices I := by
  simp only [vertices,List.mem_map,List.mem_finRange,true_and]
  exact ⟨(labels I).symm x,(labels I).apply_symm_apply x⟩

/-- The census over all vertices is the evaluator's tally. -/
theorem census_tally {I : Input} (c : List (Vertex I)) (r : ℕ) (hr : r < types c.length) :
    (census c (types c.length) (vertices I))[r]'(by rwa [length_census]) =
      Exec.tally c ((Exec.number _).symm ⟨r,hr⟩) := by
  rw [getElem_census,Exec.tally,Fintype.card_subtype,List.countP_eq_length_filter]
  have e : (Finset.univ.filter fun x => Exec.kind c x = (Exec.number _).symm ⟨r,hr⟩) =
      ((vertices I).filter fun x => decide (typeNum c x = r)).toFinset := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,List.mem_filter,
      decide_eq_true_eq]
    rw [typeNum_kind,Equiv.eq_symm_apply]
    exact ⟨fun h => ⟨mem_vertices x,by rw [h]⟩,fun h => Fin.ext h.2⟩
  rw [e,List.toFinset_card_of_nodup ((vertices_nodup I).filter _)]

end Tally

end HasseCounting.Stack.Census
