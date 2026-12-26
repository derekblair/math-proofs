import MathProofs.ATSPCore.CellDecode
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central

/-! Counting on cells. A row over the letters holds a subset of a mask and is read as
a binary number whose digits are the mask letters in list order. One pass with a
carry adds one, so a loop started at the empty subset visits every subset of the mask
once and stops when the carry leaves the top digit. A unary row counts set cells:
position `i` holds whether the count exceeds `i`. A loop whose passes follow a
numbered invariant costs the sum of its passes. -/
namespace ATSPCore.Cells
open Finset

variable {A V α : Type}

section Passes
variable [DecidableEq A]

/-- A loop whose pass `i` leads from `P i` to `P (i+1)`, with its flag set before each of
the `N` passes and clear after them. The bound of the loop only needs to cover the passes. -/
theorem loop_passes {a : A} {p : Cmd A} (N : ℕ) (P : ℕ → Store A → Prop) (cost : ℕ → ℕ)
    (go : ∀ i < N, ∀ s, P i s → s a = true) (stop : ∀ s, P N s → s a = false)
    (pass : ∀ i < N, ∀ s, P i s → ∃ s' t, Runs p s s' t ∧ P (i+1) s' ∧ t ≤ cost i)
    (K : ℕ) (hK : N ≤ K) (s : Store A) (h : P 0 s) :
    ∃ s' t, Runs (.loop K a p) s s' t ∧ P N s' ∧ t ≤ ∑ i ∈ range N, (cost i + 1) + 1 := by
  suffices key : ∀ r i, i + r = N → ∀ K, r ≤ K → ∀ s, P i s →
      ∃ s' t, Runs (.loop K a p) s s' t ∧ P N s' ∧ t ≤ ∑ m ∈ Ico i N, (cost m + 1) + 1 by
    obtain ⟨s',t,r,hp,c⟩ := key N 0 (by omega) K hK s h
    exact ⟨s',t,r,hp,by rwa [range_eq_Ico]⟩
  intro r
  induction r with
  | zero =>
    intro i hi K _ s h
    obtain rfl : i = N := by omega
    exact ⟨s,1,.exit (stop s h),h,by simp⟩
  | succ r ih =>
    intro i hi K hK s h
    obtain ⟨K,rfl⟩ : ∃ K', K = K'+1 := ⟨K-1,by omega⟩
    obtain ⟨s₁,t₁,r₁,h₁,c₁⟩ := pass i (by omega) s h
    obtain ⟨s',t',r',h',c'⟩ := ih (i+1) (by omega) K (by omega) s₁ h₁
    refine ⟨s',t₁+t'+1,.step (go i (by omega) s h) r₁ r',h',?_⟩
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    omega

end Passes

section Number
variable (m : V → Bool)

/-- The bits of `a` at the mask letters of `l`, read as a binary number with the first
letter as the lowest digit. -/
def digits : List V → (V → Bool) → ℕ
  | [], _ => 0
  | v::l, a => if m v then (a v).toNat + 2 * digits l a else digits l a

/-- The number of letters of `l` that the row `m` marks. -/
def places : List V → ℕ
  | [] => 0
  | v::l => (m v).toNat + places l

lemma digits_congr {l : List V} {a a' : V → Bool} (h : ∀ v ∈ l, a v = a' v) :
    digits m l a = digits m l a' := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [digits,h v (List.mem_cons_self ..),ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

lemma places_congr {l : List V} {m' : V → Bool} (h : ∀ v ∈ l, m v = m' v) :
    places m l = places m' l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [places,h v (List.mem_cons_self ..),ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

lemma digits_none (l : List V) : digits m l (fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [digits,ih]

lemma digits_lt {l : List V} {a : V → Bool} (h : ∀ v ∈ l, a v = true → m v = true) :
    digits m l a < 2^(places m l) := by
  induction l with
  | nil => simp [digits,places]
  | cons v l ih =>
    have ih := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [digits,places]
    cases hm : m v
    · have ha : a v = false := by
        by_contra ha
        simp only [Bool.not_eq_false] at ha
        rw [h v (List.mem_cons_self ..) ha] at hm
        contradiction
      simpa using ih
    · simp only [ite_true,Bool.toNat_true,pow_add,pow_one]
      cases a v <;> simp <;> omega

lemma digits_inj {l : List V} {a a' : V → Bool} (ha : ∀ v ∈ l, a v = true → m v = true)
    (ha' : ∀ v ∈ l, a' v = true → m v = true) (e : digits m l a = digits m l a') :
    ∀ v ∈ l, a v = a' v := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have ih := ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
      (fun u hu => ha' u (List.mem_cons_of_mem _ hu))
    simp only [digits] at e
    cases hm : m v
    · simp only [hm,Bool.false_eq_true,ite_false] at e
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · cases hu₁ : a u
        · cases hu₂ : a' u
          · rfl
          rw [ha' u (List.mem_cons_self ..) hu₂] at hm
          contradiction
        rw [ha u (List.mem_cons_self ..) hu₁] at hm
        contradiction
      exact ih e u hu
    · simp only [hm,ite_true] at e
      have same : a v = a' v := by
        cases h₁ : a v <;> cases h₂ : a' v <;> simp [h₁,h₂] at e ⊢ <;> omega
      rw [same] at e
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact same
      exact ih (by simpa using e) u hu

lemma places_eq_card [DecidableEq V] {l : List V} (nd : l.Nodup) :
    places m l = (l.toFinset.filter fun v => m v = true).card := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp nd
    rw [places,ih nd,List.toFinset_cons,filter_insert]
    cases hm : m v
    · simp
    · rw [ite_eq_left rfl,card_insert_of_notMem (fun h => hv (List.mem_toFinset.mp (mem_filter.mp h).1))]
      simp only [Bool.toNat_true]
      omega

variable [DecidableEq V]

/-- Add the carry `c` to `a` along `l`: the new bits and the outgoing carry. -/
def tick : List V → Bool → (V → Bool) → (V → Bool) × Bool
  | [], c, a => (a,c)
  | v::l, c, a => tick l (c && (!(m v && c) || a v)) (Function.update a v (a v ^^ (m v && c)))

lemma tick_out {l : List V} {c : Bool} {a : V → Bool} {v : V} (hv : v ∉ l) :
    (tick m l c a).1 v = a v := by
  induction l generalizing c a with
  | nil => rfl
  | cons u l ih =>
    rw [tick,ih fun h => hv (List.mem_cons_of_mem _ h)]
    exact Function.update_of_ne (fun e => hv (List.mem_cons.mpr (.inl e))) ..

lemma tick_off {l : List V} {c : Bool} {a : V → Bool} {v : V} (hv : m v = false) :
    (tick m l c a).1 v = a v := by
  induction l generalizing c a with
  | nil => rfl
  | cons u l ih =>
    rw [tick,ih]
    by_cases e : v = u
    · subst e
      simp [hv]
    exact Function.update_of_ne e ..

/-- The pass adds the carry: the outgoing carry is the overflow past the top digit. -/
theorem tick_spec {l : List V} (nd : l.Nodup) (c : Bool) (a : V → Bool) :
    digits m l (tick m l c a).1 + (tick m l c a).2.toNat * 2^(places m l) =
      digits m l a + c.toNat := by
  induction l generalizing c a with
  | nil => simp [tick,digits,places]
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp nd
    set c₁ := c && (!(m v && c) || a v) with hc₁
    set a₁ := Function.update a v (a v ^^ (m v && c)) with ha₁
    have h := ih nd c₁ a₁
    have e₁ : digits m l a₁ = digits m l a :=
      digits_congr m fun u hu => Function.update_of_ne (fun e => hv (by rw [← e]; exact hu)) ..
    have e₂ : (tick m l c₁ a₁).1 v = (a v ^^ (m v && c)) := by
      rw [tick_out m hv,ha₁,Function.update_self]
    rw [e₁] at h
    have unfold : tick m (v::l) c a = tick m l c₁ a₁ := rfl
    rw [unfold,digits,digits,places,e₂]
    generalize (tick m l c₁ a₁).2 = T at h ⊢
    generalize digits m l (tick m l c₁ a₁).1 = D at h ⊢
    rw [pow_add]
    generalize 2^places m l = P at h ⊢
    rw [hc₁] at h
    generalize digits m l a = E at h ⊢
    cases hm : m v <;> cases c <;> cases hav : a v <;> cases T <;> simp_all <;> omega

/-- The subsets visited by repeated passes from the empty subset. -/
def visitSet (l : List V) : ℕ → (V → Bool)
  | 0 => fun _ => false
  | i+1 => (tick m l true (visitSet l i)).1

lemma visit_sub (l : List V) (i : ℕ) {v : V} (h : visitSet m l i v = true) : m v = true := by
  induction i with
  | zero => simp [visitSet] at h
  | succ i ih =>
    by_contra hm
    rw [visitSet,tick_off m (by simpa using hm)] at h
    exact hm (ih h)

/-- Pass `i` starts at the subset with number `i`. -/
theorem visit_digits {l : List V} (nd : l.Nodup) :
    ∀ i < 2^(places m l), digits m l (visitSet m l i) = i := by
  intro i
  induction i with
  | zero => intro _; exact digits_none m l
  | succ i ih =>
    intro hi
    have s := tick_spec m nd true (visitSet m l i)
    rw [ih (by omega)] at s
    have lt := digits_lt m (l := l) (a := visitSet m l (i+1))
      fun v _ hv => visit_sub m l (i+1) hv
    rw [visitSet]
    rw [visitSet] at lt
    cases e : (tick m l true (visitSet m l i)).2
    · rw [e] at s
      simpa using s
    rw [e] at s
    simp at s
    omega

/-- The carry leaves the top digit exactly after the last subset. -/
theorem visit_carry {l : List V} (nd : l.Nodup) {i : ℕ} (hi : i < 2^(places m l)) :
    (tick m l true (visitSet m l i)).2 = decide (i+1 = 2^(places m l)) := by
  have s := tick_spec m nd true (visitSet m l i)
  rw [visit_digits m nd i hi] at s
  have lt := digits_lt m (l := l) (a := visitSet m l (i+1)) fun v _ hv => visit_sub m l (i+1) hv
  rw [visitSet] at lt
  cases e : (tick m l true (visitSet m l i)).2 <;> rw [e] at s <;> simp at s ⊢ <;> omega

/-- Every subset of the mask is visited. -/
theorem visit_cover {l : List V} (nd : l.Nodup) {a : V → Bool}
    (ha : ∀ v ∈ l, a v = true → m v = true) :
    ∃ i < 2^(places m l), ∀ v ∈ l, visitSet m l i v = a v := by
  have lt := digits_lt m ha
  refine ⟨digits m l a,lt,digits_inj m (fun v _ hv => visit_sub m l _ hv) ha ?_⟩
  exact visit_digits m nd _ lt

/-- Distinct passes visit distinct subsets. -/
theorem visit_inj {l : List V} (nd : l.Nodup) {i i' : ℕ} (hi : i < 2^(places m l))
    (hi' : i' < 2^(places m l)) (h : ∀ v ∈ l, visitSet m l i v = visitSet m l i' v) : i = i' := by
  rw [← visit_digits m nd i hi,← visit_digits m nd i' hi',digits_congr m h]

end Number

/-- Enumerating all subsets costs at most a factor `q+1` over the balanced ones. -/
theorem pow_le_central (q : ℕ) : 2^q ≤ (q+1) * q.choose (q/2) := by
  rw [← Nat.sum_range_choose q]
  calc ∑ i ∈ range (q+1), q.choose i ≤ ∑ _i ∈ range (q+1), q.choose (q/2) :=
        sum_le_sum fun i _ => Nat.choose_le_middle i q
    _ = (q+1) * q.choose (q/2) := by simp

/-! ### Commands -/

/-- One digit of the increment. -/
def tickStep (mask sub : V → A) (carry t u : A) (v : V) : Cmd A :=
  .seq (.gate (· && ·) (mask v) carry t)
    (.seq (.gate (fun p q => !p || q) t (sub v) u)
      (.seq (.gate (· && ·) carry u carry) (.gate (fun p q => p ^^ q) (sub v) t (sub v))))

/-- Add one to the subset row along `l`. -/
def tickCmd (mask sub : V → A) (carry t u : A) (l : List V) : Cmd A :=
  .seq (put true carry) (each l (tickStep mask sub carry t u))

/-- Raise position `i` of a unary row when the bit `w` and position `i-1` are set. -/
def bumpAt (row : ℕ → A) (t w : A) (i : ℕ) : Cmd A :=
  if i = 0 then .gate (· || ·) (row 0) w (row 0)
  else .seq (.gate (· && ·) w (row (i-1)) t) (.gate (· || ·) (row i) t (row i))

/-- Positions `k-1` down to `0`. -/
def bumpDown (row : ℕ → A) (t w : A) : ℕ → Cmd A
  | 0 => .nop
  | k+1 => .seq (bumpAt row t w k) (bumpDown row t w k)

/-- Count the set bits along `l` in the first `k` positions of a unary row. -/
def countCmd (row : ℕ → A) (t : A) (k : ℕ) (l : List V) (bit : V → A) : Cmd A :=
  .seq (clearRow row k) (each l fun v => bumpDown row t (bit v) k)

/-- Compare a unary count with half of another: position `a` of `low` against
position `2a+1` of `high`, for every `a < n`. -/
def halfCmd (ok t : A) (low high : ℕ → A) (n : ℕ) : Cmd A :=
  .seq (put true ok) (each (List.range n) fun a =>
    .seq (.gate (fun p q => p == q) (low a) (high (2*a+1)) t) (.gate (· && ·) ok t ok))

section Size

lemma size_tick (mask sub : V → A) (carry t u : A) (l : List V) :
    (tickCmd mask sub carry t u l).size ≤ 8*l.length + 3 := by
  have := size_each l (tickStep mask sub carry t u) (k := 7) fun _ _ => by
    simp [tickStep,Cmd.size]
  simp only [tickCmd,Cmd.size,put]
  omega

lemma size_bumpDown (row : ℕ → A) (t w : A) (k : ℕ) : (bumpDown row t w k).size ≤ 4*k+1 := by
  induction k with
  | zero => simp [bumpDown,Cmd.size]
  | succ k ih =>
    have : (bumpAt row t w k).size ≤ 3 := by unfold bumpAt; split <;> simp [Cmd.size]
    simp only [bumpDown,Cmd.size]
    omega

lemma size_count (row : ℕ → A) (t : A) (k : ℕ) (l : List V) (bit : V → A) :
    (countCmd row t k l bit).size ≤ 2*k + l.length*(4*k+2) + 3 := by
  have a : (clearRow row k).size = 2*k+1 := by simp [clearRow,put]
  have b := size_each l (fun v => bumpDown row t (bit v) k) (k := 4*k+1)
    fun v _ => size_bumpDown row t (bit v) k
  rw [show 4*k+1+1 = 4*k+2 by omega] at b
  simp only [countCmd,Cmd.size,a]
  omega

lemma size_half (ok t : A) (low high : ℕ → A) (n : ℕ) :
    (halfCmd ok t low high n).size ≤ 4*n + 3 := by
  have := size_each (List.range n) (fun a => Cmd.seq (.gate (fun p q => p == q) (low a)
    (high (2*a+1)) t) (.gate (· && ·) ok t ok)) (k := 3) fun _ _ => by simp [Cmd.size]
  simp only [halfCmd,Cmd.size,put,List.length_range] at this ⊢
  omega

end Size

section Uses
variable {Q : A → Prop}

lemma uses_tick {mask sub : V → A} {carry t u : A} {l : List V} (hm : ∀ v, Q (mask v))
    (hs : ∀ v, Q (sub v)) (hc : Q carry) (ht : Q t) (hu : Q u) :
    (tickCmd mask sub carry t u l).Uses Q :=
  ⟨⟨hc,hc,hc⟩,uses_each.mpr fun v _ =>
    ⟨⟨hm v,hc,ht⟩,⟨ht,hs v,hu⟩,⟨hc,hu,hc⟩,⟨hs v,ht,hs v⟩⟩⟩

lemma uses_bumpDown {row : ℕ → A} {t w : A} {k : ℕ} (hr : ∀ i < k, Q (row i)) (ht : Q t)
    (hw : Q w) : (bumpDown row t w k).Uses Q := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih fun i hi => hr i (by omega)⟩
    unfold bumpAt
    split
    · exact ⟨hr 0 (by omega),hw,hr 0 (by omega)⟩
    exact ⟨⟨hw,hr _ (by omega),ht⟩,⟨hr _ (by omega),ht,hr _ (by omega)⟩⟩

/-- Counting touches only the first `k` positions of the row. -/
lemma uses_count {row : ℕ → A} {t : A} {k : ℕ} {l : List V} {bit : V → A}
    (hr : ∀ i < k, Q (row i)) (ht : Q t) (hb : ∀ v, Q (bit v)) :
    (countCmd row t k l bit).Uses Q :=
  ⟨uses_each.mpr fun i hi => have h := hr i (List.mem_range.mp hi); ⟨h,h,h⟩,
    uses_each.mpr fun v _ => uses_bumpDown hr ht (hb v)⟩

/-- The comparison touches the first `n` positions of `low` and `2n` of `high`. -/
lemma uses_half {ok t : A} {low high : ℕ → A} {n : ℕ} (hok : Q ok) (ht : Q t)
    (hl : ∀ i < n, Q (low i)) (hh : ∀ i < 2*n, Q (high i)) : (halfCmd ok t low high n).Uses Q :=
  ⟨⟨hok,hok,hok⟩,uses_each.mpr fun a ha => have h := List.mem_range.mp ha;
    ⟨⟨hl a h,hh _ (by omega),ht⟩,⟨hok,ht,hok⟩⟩⟩

end Uses

section Runs
variable [DecidableEq A]

/-- Distinct cells of the counter. -/
structure Counter (mask sub : V → A) (carry t u : A) : Prop where
  sub_inj : ∀ v w, sub v = sub w → v = w
  mask_sub : ∀ v w, mask v ≠ sub w
  carry_mask : ∀ v, carry ≠ mask v
  carry_sub : ∀ v, carry ≠ sub v
  t_mask : ∀ v, t ≠ mask v
  t_sub : ∀ v, t ≠ sub v
  u_mask : ∀ v, u ≠ mask v
  u_sub : ∀ v, u ≠ sub v
  ct : carry ≠ t
  cu : carry ≠ u
  tu : t ≠ u

variable [DecidableEq V] {mask sub : V → A} {carry t u : A}

omit [DecidableEq V] in
lemma tickStep_run (h : Counter mask sub carry t u) (v : V) (s : Store A) :
    ∃ s', Runs (tickStep mask sub carry t u v) s s' 4 ∧
      s' carry = (s carry && (!(s (mask v) && s carry) || s (sub v))) ∧
      s' (sub v) = (s (sub v) ^^ (s (mask v) && s carry)) ∧
      ∀ z, z ≠ carry → z ≠ t → z ≠ u → z ≠ sub v → s' z = s z := by
  let s₁ := Function.update s t (s (mask v) && s carry)
  let s₂ := Function.update s₁ u (!s₁ t || s₁ (sub v))
  let s₃ := Function.update s₂ carry (s₂ carry && s₂ u)
  let s₄ := Function.update s₃ (sub v) (s₃ (sub v) ^^ s₃ t)
  have run : Runs (tickStep mask sub carry t u v) s s₄ (1+(1+(1+1))) :=
    (Runs.gate _ _ _ _ s).seq ((Runs.gate _ _ _ _ s₁).seq
      ((Runs.gate _ _ _ _ s₂).seq (Runs.gate _ _ _ _ s₃)))
  have a₁ : s₁ t = (s (mask v) && s carry) := Function.update_self ..
  have b₁ : s₁ (sub v) = s (sub v) := Function.update_of_ne (h.t_sub v).symm ..
  have c₁ : s₁ carry = s carry := Function.update_of_ne h.ct ..
  have a₂ : s₂ t = s₁ t := Function.update_of_ne h.tu ..
  have b₂ : s₂ (sub v) = s₁ (sub v) := Function.update_of_ne (h.u_sub v).symm ..
  have c₂ : s₂ carry = s₁ carry := Function.update_of_ne h.cu ..
  have u₂ : s₂ u = (!s₁ t || s₁ (sub v)) := Function.update_self ..
  have a₃ : s₃ t = s₂ t := Function.update_of_ne h.ct.symm ..
  have b₃ : s₃ (sub v) = s₂ (sub v) := Function.update_of_ne (h.carry_sub v).symm ..
  have c₃ : s₃ carry = (s₂ carry && s₂ u) := Function.update_self ..
  refine ⟨s₄,run,?_,?_,?_⟩
  · rw [show s₄ carry = s₃ carry from Function.update_of_ne (h.carry_sub v) ..,c₃,c₂,c₁,u₂,a₁,b₁]
  · rw [show s₄ (sub v) = (s₃ (sub v) ^^ s₃ t) from Function.update_self ..,b₃,b₂,b₁,a₃,a₂,a₁]
  intro z hc ht hu hs
  simp only [s₄,s₃,s₂,s₁]
  rw [Function.update_of_ne hs,Function.update_of_ne hc,Function.update_of_ne hu,
    Function.update_of_ne ht]

/-- The passes over the digits compute `tick` from the stored carry, in four steps per
digit. Only the subset row, the carry and two scratch cells change. -/
theorem ticks_run (h : Counter mask sub carry t u) {l : List V} (nd : l.Nodup) (s : Store A) :
    ∃ s', Runs (each l (tickStep mask sub carry t u)) s s' (4*l.length) ∧
      (∀ v, s' (sub v) = (tick (fun v => s (mask v)) l (s carry) (fun v => s (sub v))).1 v) ∧
      s' carry = (tick (fun v => s (mask v)) l (s carry) (fun v => s (sub v))).2 ∧
      ∀ z, z ≠ carry → z ≠ t → z ≠ u → (∀ v, z ≠ sub v) → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,fun v => rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨s₁,r₁,c₁,b₁,k₁⟩ := tickStep_run h v s
    obtain ⟨s',r',b',c',k'⟩ := ih nd s₁
    have m₁ : (fun w => s₁ (mask w)) = fun w => s (mask w) := funext fun w =>
      k₁ _ (h.carry_mask w).symm (h.t_mask w).symm (h.u_mask w).symm (h.mask_sub w v)
    have a₁ : (fun w => s₁ (sub w)) =
        Function.update (fun w => s (sub w)) v (s (sub v) ^^ (s (mask v) && s carry)) := by
      funext w
      by_cases e : w = v
      · subst e
        rw [Function.update_self]
        exact b₁
      rw [Function.update_of_ne e]
      exact k₁ _ (h.carry_sub w).symm (h.t_sub w).symm (h.u_sub w).symm
        fun e' => e (h.sub_inj _ _ e')
    refine ⟨s',(r₁.seq r').cast (by simp only [List.length_cons]; omega),?_,?_,?_⟩
    · intro w
      rw [b' w,m₁,a₁,c₁]
      rfl
    · rw [c',m₁,a₁,c₁]
      rfl
    intro z hc ht hu hs
    rw [k' z hc ht hu hs,k₁ z hc ht hu (hs v)]

/-- Add one to the subset row. -/
theorem tick_run (h : Counter mask sub carry t u) {l : List V} (nd : l.Nodup) (s : Store A) :
    ∃ s', Runs (tickCmd mask sub carry t u l) s s' (4*l.length+1) ∧
      (∀ v, s' (sub v) = (tick (fun v => s (mask v)) l true (fun v => s (sub v))).1 v) ∧
      s' carry = (tick (fun v => s (mask v)) l true (fun v => s (sub v))).2 ∧
      ∀ z, z ≠ carry → z ≠ t → z ≠ u → (∀ v, z ≠ sub v) → s' z = s z := by
  let s₀ := Function.update s carry true
  obtain ⟨s',r',b',c',k'⟩ := ticks_run h nd s₀
  have m₀ : (fun w => s₀ (mask w)) = fun w => s (mask w) :=
    funext fun w => Function.update_of_ne (h.carry_mask w).symm ..
  have a₀ : (fun w => s₀ (sub w)) = fun w => s (sub w) :=
    funext fun w => Function.update_of_ne (h.carry_sub w).symm ..
  have e₀ : s₀ carry = true := Function.update_self ..
  refine ⟨s',((run_put true carry s).seq r').cast (by omega),?_,?_,?_⟩
  · intro v
    rw [b' v,m₀,a₀,e₀]
  · rw [c',m₀,a₀,e₀]
  intro z hc ht hu hs
  rw [k' z hc ht hu hs]
  exact Function.update_of_ne hc ..

lemma bump_value (c i : ℕ) (β : Bool) :
    (if i = 0 then decide (0 < c) || β else decide (i < c) || (β && decide (i-1 < c))) =
      decide (i < c + β.toNat) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h0 : i = 0
  · subst h0
    cases β <;> simp
  cases β
  · simp [h0]
  simp [h0]
  omega

/-- One position of a unary increment. -/
lemma bumpAt_run {row : ℕ → A} {t w : A} (h : Lane row t w) {c i : ℕ} {s : Store A}
    (hs : ∀ j ≤ i, s (row j) = decide (j < c)) :
    ∃ s' u, Runs (bumpAt row t w i) s s' u ∧ u ≤ 2 ∧
      s' (row i) = decide (i < c + (s w).toNat) ∧ ∀ z, z ≠ row i → z ≠ t → s' z = s z := by
  rw [← bump_value]
  unfold bumpAt
  by_cases h0 : i = 0
  · subst h0
    refine ⟨_,1,Runs.gate _ _ _ _ s,by omega,?_,fun z hz _ => Function.update_of_ne hz ..⟩
    simp [hs 0 le_rfl]
  simp only [h0,ite_false]
  let s₁ := Function.update s t (s w && s (row (i-1)))
  have e₁ : s₁ (row i) = s (row i) := Function.update_of_ne (h.noCarry _) ..
  have e₂ : s₁ t = (s w && s (row (i-1))) := Function.update_self ..
  refine ⟨_,1+1,(Runs.gate _ _ _ _ s).seq (Runs.gate _ _ _ _ s₁),le_rfl,?_,fun z hz ht => ?_⟩
  · rw [Function.update_self,e₁,e₂,hs _ (by omega),hs _ (by omega)]
  rw [Function.update_of_ne hz]
  exact Function.update_of_ne ht ..

/-- A unary increment over the positions below `k`. -/
lemma bumpDown_run {row : ℕ → A} {t w : A} (h : Lane row t w) (c : ℕ) :
    ∀ k (s : Store A), (∀ j < k, s (row j) = decide (j < c)) →
      ∃ s' u, Runs (bumpDown row t w k) s s' u ∧ u ≤ 2*k ∧
        (∀ j < k, s' (row j) = decide (j < c + (s w).toNat)) ∧
        ∀ z, (∀ j < k, z ≠ row j) → z ≠ t → s' z = s z
  | 0, s, _ => ⟨s,0,.nop s,le_rfl,fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ _ => rfl⟩
  | k+1, s, hs => by
    obtain ⟨s₁,t₁,r₁,b₁,v₁,k₁⟩ := bumpAt_run h (i := k) (c := c) fun j hj => hs j (by omega)
    have w₁ : s₁ w = s w := k₁ w (fun e => h.noWord k e.symm) h.sep.symm
    have low (j : ℕ) (hj : j < k) : s₁ (row j) = decide (j < c) := by
      rw [k₁ (row j) (fun e => by have := h.inj _ _ e; omega) (h.noCarry j)]
      exact hs j (by omega)
    obtain ⟨s₂,t₂,r₂,b₂,v₂,k₂⟩ := bumpDown_run h c k s₁ low
    refine ⟨s₂,t₁+t₂,r₁.seq r₂,by omega,fun j hj => ?_,fun z hz hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · rw [v₂ j hj,w₁]
      rw [k₂ (row j) (fun i hi e => by have := h.inj _ _ e; omega) (h.noCarry _),v₁]
    rw [k₂ z (fun j hj => hz j (by omega)) hc,k₁ z (hz k (by omega)) hc]

omit [DecidableEq V] in
lemma bumps_run {row : ℕ → A} {t : A} {bit : V → A} (k : ℕ) :
    ∀ (l : List V), (∀ v ∈ l, Lane row t (bit v)) → ∀ (c : ℕ) (s : Store A),
      (∀ j < k, s (row j) = decide (j < c)) →
      ∃ s' u, Runs (each l fun v => bumpDown row t (bit v) k) s s' u ∧ u ≤ l.length*(2*k) ∧
        (∀ j < k, s' (row j) = decide (j < c + places (fun v => s (bit v)) l)) ∧
        ∀ z, (∀ j < k, z ≠ row j) → z ≠ t → s' z = s z
  | [], _, c, s, hs => ⟨s,0,.nop s,by simp,fun j hj => by simpa [places] using hs j hj,
      fun _ _ _ => rfl⟩
  | v::l, hl, c, s, hs => by
    have lane := hl v (List.mem_cons_self ..)
    obtain ⟨s₁,t₁,r₁,b₁,v₁,k₁⟩ := bumpDown_run lane c k s hs
    have keep (u : V) (hu : u ∈ l) : s₁ (bit u) = s (bit u) :=
      k₁ _ (fun j _ e => (hl u (List.mem_cons_of_mem _ hu)).noWord j e.symm)
        (hl u (List.mem_cons_of_mem _ hu)).sep.symm
    obtain ⟨s₂,t₂,r₂,b₂,v₂,k₂⟩ :=
      bumps_run k l (fun u hu => hl u (List.mem_cons_of_mem _ hu)) _ s₁ v₁
    refine ⟨s₂,t₁+t₂,r₁.seq r₂,?_,fun j hj => ?_,fun z hz ht => ?_⟩
    · have e : (l.length+1)*(2*k) = l.length*(2*k) + 2*k := by ring
      rw [List.length_cons,e]
      omega
    · rw [v₂ j hj,places_congr _ fun u hu => keep u hu,places,Nat.add_assoc]
    rw [k₂ z hz ht,k₁ z hz ht]

omit [DecidableEq V] in
/-- The unary row holds the number of set bits along `l`, after at most `k` steps for
clearing and `2k` steps per letter. -/
theorem count_run {row : ℕ → A} {t : A} {bit : V → A} (inj : ∀ i j, row i = row j → i = j)
    (k : ℕ) (l : List V) (hl : ∀ v ∈ l, Lane row t (bit v)) (s : Store A) :
    ∃ s' u, Runs (countCmd row t k l bit) s s' u ∧ u ≤ k + l.length*(2*k) ∧
      (∀ j < k, s' (row j) = decide (j < places (fun v => s (bit v)) l)) ∧
      ∀ z, (∀ j < k, z ≠ row j) → z ≠ t → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := clear_run inj k s
  have keep (u : V) (hu : u ∈ l) : s₁ (bit u) = s (bit u) :=
    k₁ _ fun j _ e => (hl u hu).noWord j e.symm
  obtain ⟨s₂,t₂,r₂,b₂,v₂,k₂⟩ := bumps_run k l hl 0 s₁ fun j hj => by simp [v₁ j hj]
  refine ⟨s₂,k+t₂,r₁.seq r₂,by omega,fun j hj => ?_,fun z hz ht => ?_⟩
  · rw [v₂ j hj,places_congr _ fun u hu => keep u hu,Nat.zero_add]
  rw [k₂ z hz ht,k₁ z hz]

omit [DecidableEq A] in
lemma all_eq_of {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons,h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A running conjunction of two-input tests into one accumulator. -/
theorem each_all (l : List α) (f : Bool → Bool → Bool) (x y : α → A) (ok t : A)
    (hot : ok ≠ t) (hx : ∀ a, x a ≠ ok ∧ x a ≠ t) (hy : ∀ a, y a ≠ ok ∧ y a ≠ t)
    (s : Store A) :
    ∃ s', Runs (each l fun a => .seq (.gate f (x a) (y a) t) (.gate (· && ·) ok t ok)) s s'
        (2*l.length) ∧
      s' ok = (s ok && l.all fun a => f (s (x a)) (s (y a))) ∧
      ∀ z, z ≠ ok → z ≠ t → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,by simp,fun _ _ _ => rfl⟩
  | cons a l ih =>
    let s₁ := Function.update s t (f (s (x a)) (s (y a)))
    let s₂ := Function.update s₁ ok (s₁ ok && s₁ t)
    have e₁ : s₂ ok = (s ok && f (s (x a)) (s (y a))) := by
      simp only [s₂,s₁,Function.update_self,Function.update_of_ne hot]
    have same (z : A) (hz₁ : z ≠ ok) (hz₂ : z ≠ t) : s₂ z = s z := by
      simp only [s₂,s₁]
      rw [Function.update_of_ne hz₁,Function.update_of_ne hz₂]
    obtain ⟨s',r',v',k'⟩ := ih s₂
    have gx : (fun a => f (s₂ (x a)) (s₂ (y a))) = fun a => f (s (x a)) (s (y a)) :=
      funext fun a => by rw [same _ (hx a).1 (hx a).2,same _ (hy a).1 (hy a).2]
    refine ⟨s',(((Runs.gate f (x a) (y a) t s).seq
      (Runs.gate (· && ·) ok t ok s₁)).seq r').cast (by simp only [List.length_cons]; omega),
      ?_,fun z h₁ h₂ => by rw [k' z h₁ h₂,same z h₁ h₂]⟩
    rw [v',e₁,gx,List.all_cons,Bool.and_assoc]

lemma half_iff {n cA cS : ℕ} (hA : cA ≤ n) (hS : cS ≤ n) :
    ((List.range n).all fun a => decide (a < cA) == decide (2*a+1 < cS)) =
      decide (cA = cS/2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq,decide_eq_decide,decide_eq_true_eq]
  constructor
  · intro h
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · have := h cA (by omega)
      omega
    have := h (cS/2) (by omega)
    omega
  rintro rfl a _
  omega

/-- The test cell is set exactly when the first count is half of the second, rounded
down. Both counts are at most `n` and the second row covers `2n` positions. -/
theorem half_run {ok t : A} {low high : ℕ → A} {n cA cS : ℕ} (hot : ok ≠ t)
    (hl : ∀ i, low i ≠ ok ∧ low i ≠ t) (hh : ∀ i, high i ≠ ok ∧ high i ≠ t)
    (hA : cA ≤ n) (hS : cS ≤ n) (s : Store A) (sl : ∀ i < n, s (low i) = decide (i < cA))
    (sh : ∀ i < 2*n, s (high i) = decide (i < cS)) :
    ∃ s', Runs (halfCmd ok t low high n) s s' (2*n+1) ∧ s' ok = decide (cA = cS/2) ∧
      ∀ z, z ≠ ok → z ≠ t → s' z = s z := by
  let s₀ := Function.update s ok true
  have same (z : A) (hz : z ≠ ok) : s₀ z = s z := Function.update_of_ne hz ..
  obtain ⟨s',r',v',k'⟩ := each_all (List.range n) (fun p q => p == q) low
    (fun a => high (2*a+1)) ok t hot hl (fun a => hh _) s₀
  refine ⟨s',((run_put true ok s).seq r').cast (by simp only [List.length_range]; omega),?_,
    fun z h₁ h₂ => by rw [k' z h₁ h₂,same z h₁]⟩
  rw [v',show s₀ ok = true from Function.update_self ..,Bool.true_and,← half_iff hA hS]
  apply all_eq_of
  intro a ha
  have ha := List.mem_range.mp ha
  rw [same _ (hl a).1,same _ (hh _).1,sl a ha,sh _ (by omega)]

end Runs

end ATSPCore.Cells
