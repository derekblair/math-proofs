import MathProofs.ATSPCore.CellMachine
import MathProofs.ATSPCore.Binary

/-! Binary parameters on cells. A row of `n` cells holds the saturated
prefix `i < v` of a number `v`. Doubling and adding a bit rewrites the row
in place from the top position down, so each gate reads only positions that
still hold the old prefix. A chain of tests on the row then runs the command
for the capped value `min v n`. No register ever holds the number itself. -/
namespace ATSPCore.Cells

variable {A : Type}

/-- Rewrite position `i` of the row from the old positions `i/2` and `i/2-1`. -/
def shiftAt (row : ℕ → A) (carry w : A) (i : ℕ) : Cmd A :=
  if i = 0 then .gate (· || ·) (row 0) w (row 0)
  else if i % 2 = 1 then copy (row (i/2)) (row i)
  else .seq (.gate (· && ·) w (row (i/2-1)) carry) (.gate (· || ·) (row (i/2)) carry (row i))

/-- Positions `k-1` down to `0`. -/
def shiftDown (row : ℕ → A) (carry w : A) : ℕ → Cmd A
  | 0 => .nop
  | k+1 => .seq (shiftAt row carry w k) (shiftDown row carry w k)

/-- Clear the first `n` cells of the row. -/
def clearRow (row : ℕ → A) (n : ℕ) : Cmd A := each (List.range n) fun i => put false (row i)

/-- Clear the row, then double and add each bit of the little-endian word,
the most significant bit first. -/
def binaryCmd (row : ℕ → A) (carry : A) (n : ℕ) : List A → Cmd A
  | [] => clearRow row n
  | w::ws => .seq (binaryCmd row carry n ws) (shiftDown row carry w n)

/-- Test positions `i, i+1, …` of the row and run `body` at the first unset
position, or at `i+k` when the next `k` positions are all set. -/
def pickCmd (row : ℕ → A) (body : ℕ → Cmd A) : ℕ → ℕ → Cmd A
  | i, 0 => body i
  | i, k+1 => .test (row i) (pickCmd row body (i+1) k) (body i)

section Size

lemma size_shiftAt (row : ℕ → A) (carry w : A) (i : ℕ) : (shiftAt row carry w i).size ≤ 3 := by
  unfold shiftAt
  split_ifs <;> simp [Cmd.size,copy]

lemma size_shiftDown (row : ℕ → A) (carry w : A) (k : ℕ) :
    (shiftDown row carry w k).size ≤ 4*k+1 := by
  induction k with
  | zero => simp [shiftDown,Cmd.size]
  | succ k ih =>
    have := size_shiftAt row carry w k
    simp only [shiftDown,Cmd.size]
    omega

lemma size_binary (row : ℕ → A) (carry : A) (n : ℕ) (ws : List A) :
    (binaryCmd row carry n ws).size ≤ 2*n+1 + ws.length*(4*n+2) := by
  induction ws with
  | nil => simp [binaryCmd,clearRow,put]
  | cons w ws ih =>
    have := size_shiftDown row carry w n
    have e : (ws.length+1)*(4*n+2) = ws.length*(4*n+2) + (4*n+2) := by ring
    simp only [binaryCmd,Cmd.size,List.length_cons,e]
    omega

lemma size_pick (row : ℕ → A) (body : ℕ → Cmd A) {B : ℕ} :
    ∀ k i, (∀ j, i ≤ j → j ≤ i+k → (body j).size ≤ B) →
      (pickCmd row body i k).size ≤ (k+1)*(B+1)
  | 0, i, hb => by
    have := hb i le_rfl (by omega)
    simp only [pickCmd]
    omega
  | k+1, i, hb => by
    have h₁ := size_pick row body k (i+1) fun j h₁ h₂ => hb j (by omega) (by omega)
    have h₂ := hb i le_rfl (by omega)
    simp only [pickCmd,Cmd.size]
    nlinarith

end Size

section Uses

lemma uses_shiftAt {Q : A → Prop} {row : ℕ → A} {carry w : A} {i n : ℕ} (hi : i < n)
    (hr : ∀ j < n, Q (row j)) (hc : Q carry) (hw : Q w) : (shiftAt row carry w i).Uses Q := by
  unfold shiftAt
  split_ifs with h0 h1
  · exact ⟨hr 0 (by omega),hw,hr 0 (by omega)⟩
  · exact ⟨hr _ (by omega),hr _ (by omega),hr _ (by omega)⟩
  exact ⟨⟨hw,hr _ (by omega),hc⟩,hr _ (by omega),hc,hr _ hi⟩

lemma uses_shiftDown {Q : A → Prop} {row : ℕ → A} {carry w : A} {n : ℕ}
    (hr : ∀ j < n, Q (row j)) (hc : Q carry) (hw : Q w) :
    ∀ k ≤ n, (shiftDown row carry w k).Uses Q
  | 0, _ => trivial
  | k+1, hk => ⟨uses_shiftAt (by omega) hr hc hw,uses_shiftDown hr hc hw k (by omega)⟩

lemma uses_binary {Q : A → Prop} {row : ℕ → A} {carry : A} {n : ℕ}
    (hr : ∀ j < n, Q (row j)) (hc : Q carry) :
    ∀ ws : List A, (∀ w ∈ ws, Q w) → (binaryCmd row carry n ws).Uses Q
  | [], _ => uses_each.mpr fun i hi =>
      have h := hr i (List.mem_range.mp hi)
      ⟨h,h,h⟩
  | w::ws, hw => ⟨uses_binary hr hc ws fun v hv => hw v (List.mem_cons_of_mem _ hv),
      uses_shiftDown hr hc (hw w (List.mem_cons_self ..)) n le_rfl⟩

lemma uses_pick {Q : A → Prop} {row : ℕ → A} {body : ℕ → Cmd A} :
    ∀ k i, (∀ j, i ≤ j → j < i+k → Q (row j)) → (∀ j, i ≤ j → j ≤ i+k → (body j).Uses Q) →
      (pickCmd row body i k).Uses Q
  | 0, i, _, hb => hb i le_rfl (by omega)
  | k+1, i, hr, hb => ⟨hr i le_rfl (by omega),
      uses_pick k (i+1) (fun j h₁ h₂ => hr j (by omega) (by omega))
        (fun j h₁ h₂ => hb j (by omega) (by omega)),
      hb i le_rfl (by omega)⟩

end Uses

section Runs
variable [DecidableEq A]

/-- The row cells, the carry cell and one word cell are distinct. -/
structure Lane (row : ℕ → A) (carry w : A) : Prop where
  inj : ∀ i j, row i = row j → i = j
  noCarry : ∀ i, row i ≠ carry
  noWord : ∀ i, row i ≠ w
  sep : carry ≠ w

lemma shift_value (v i : ℕ) (β : Bool) :
    (if i = 0 then decide (0 < v) || β
      else if i % 2 = 1 then decide (i/2 < v)
      else decide (i/2 < v) || (β && decide (i/2-1 < v))) = decide (i < 2*v + β.toNat) := by
  apply Bool.eq_iff_iff.mpr
  cases β <;> by_cases h0 : i = 0 <;> by_cases h1 : i % 2 = 1 <;> simp [h0,h1] <;> omega

/-- One position of the shift: the prefix of `v` becomes the prefix of `2v` plus the bit. -/
lemma shiftAt_run {row : ℕ → A} {carry w : A} (h : Lane row carry w) {v i : ℕ}
    {s : Store A} (hs : ∀ j ≤ i, s (row j) = decide (j < v)) :
    ∃ s' t, Runs (shiftAt row carry w i) s s' t ∧ t ≤ 2 ∧
      s' (row i) = decide (i < 2*v + (s w).toNat) ∧
      ∀ z, z ≠ row i → z ≠ carry → s' z = s z := by
  rw [← shift_value]
  unfold shiftAt
  by_cases h0 : i = 0
  · subst h0
    refine ⟨_,1,Runs.gate _ _ _ _ s,by omega,?_,fun z hz _ => Function.update_of_ne hz ..⟩
    simp [hs 0 le_rfl]
  by_cases h1 : i % 2 = 1
  · simp only [h0,h1,ite_true,ite_false]
    refine ⟨_,1,run_copy _ _ s,by omega,?_,fun z hz _ => Function.update_of_ne hz ..⟩
    rw [Function.update_self,hs _ (by omega)]
  simp only [h0,h1,ite_false]
  let s₁ := Function.update s carry (s w && s (row (i/2-1)))
  have e₁ : s₁ (row (i/2)) = s (row (i/2)) := Function.update_of_ne (h.noCarry _) ..
  have e₂ : s₁ carry = (s w && s (row (i/2-1))) := Function.update_self ..
  refine ⟨_,1+1,(Runs.gate _ _ _ _ s).seq (Runs.gate _ _ _ _ s₁),le_rfl,?_,fun z hz hc => ?_⟩
  · rw [Function.update_self,e₁,e₂,hs _ (by omega),hs _ (by omega)]
  rw [Function.update_of_ne hz]
  exact Function.update_of_ne hc ..

/-- A whole shift: every position below `k` moves from the prefix of `v` to that of
`2v` plus the bit, in at most two steps per position. -/
lemma shiftDown_run {row : ℕ → A} {carry w : A} (h : Lane row carry w) (v : ℕ) :
    ∀ k (s : Store A), (∀ j < k, s (row j) = decide (j < v)) →
      ∃ s' t, Runs (shiftDown row carry w k) s s' t ∧ t ≤ 2*k ∧
        (∀ j < k, s' (row j) = decide (j < 2*v + (s w).toNat)) ∧
        ∀ z, (∀ j < k, z ≠ row j) → z ≠ carry → s' z = s z
  | 0, s, _ => ⟨s,0,.nop s,le_rfl,fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ _ => rfl⟩
  | k+1, s, hs => by
    obtain ⟨s₁,t₁,r₁,b₁,v₁,k₁⟩ := shiftAt_run h (i := k) (v := v) fun j hj => hs j (by omega)
    have w₁ : s₁ w = s w := k₁ w (fun e => h.noWord k e.symm) h.sep.symm
    have low (j : ℕ) (hj : j < k) : s₁ (row j) = decide (j < v) := by
      rw [k₁ (row j) (fun e => by have := h.inj _ _ e; omega) (h.noCarry j)]
      exact hs j (by omega)
    obtain ⟨s₂,t₂,r₂,b₂,v₂,k₂⟩ := shiftDown_run h v k s₁ low
    refine ⟨s₂,t₁+t₂,r₁.seq r₂,by omega,fun j hj => ?_,fun z hz hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · rw [v₂ j hj,w₁]
      rw [k₂ (row j) (fun i hi e => by have := h.inj _ _ e; omega) (h.noCarry _),v₁]
    rw [k₂ z (fun j hj => hz j (by omega)) hc,k₁ z (hz k (by omega)) hc]

lemma clear_run {row : ℕ → A} (inj : ∀ i j, row i = row j → i = j) (n : ℕ) (s : Store A) :
    ∃ s', Runs (clearRow row n) s s' n ∧ (∀ j < n, s' (row j) = false) ∧
      ∀ z, (∀ j < n, z ≠ row j) → s' z = s z := by
  obtain ⟨s',run,val,keep⟩ := each_gates (List.range n) (fun _ _ _ => false) row row row
    (List.nodup_range) (fun x _ y _ ne => by
      have e : row x ≠ row y := fun e => ne (inj _ _ e)
      exact ⟨e,e,e⟩) s
  rw [List.length_range] at run
  refine ⟨s',run,fun j hj => val j (List.mem_range.mpr hj),fun z hz => keep z fun x hx => ?_⟩
  exact (hz x (List.mem_range.mp hx)).symm

/-- The decoded row is the saturated prefix of the binary value of the word, after at
most `n` steps for clearing and `2n` steps per bit. Only the row and the carry change. -/
theorem binary_run {row : ℕ → A} {carry : A} (n : ℕ) (inj : ∀ i j, row i = row j → i = j) :
    ∀ ws : List A, (∀ w ∈ ws, Lane row carry w) → ∀ s : Store A,
      ∃ s' t, Runs (binaryCmd row carry n ws) s s' t ∧ t ≤ n + ws.length*(2*n) ∧
        (∀ j < n, s' (row j) = decide (j < Meter.number (ws.map s))) ∧
        ∀ z, (∀ j < n, z ≠ row j) → z ≠ carry → s' z = s z
  | [], _, s => by
    obtain ⟨s',r,v,k⟩ := clear_run inj n s
    refine ⟨s',n,r,by simp,fun j hj => ?_,fun z hz _ => k z hz⟩
    rw [v j hj]
    simp [Meter.number]
  | w::ws, hl, s => by
    have lane := hl w (List.mem_cons_self ..)
    obtain ⟨s₁,t₁,r₁,b₁,v₁,k₁⟩ :=
      binary_run n inj ws (fun u hu => hl u (List.mem_cons_of_mem _ hu)) s
    have w₁ : s₁ w = s w := k₁ w (fun j _ e => lane.noWord j e.symm) lane.sep.symm
    obtain ⟨s₂,t₂,r₂,b₂,v₂,k₂⟩ := shiftDown_run lane _ n s₁ v₁
    refine ⟨s₂,t₁+t₂,r₁.seq r₂,?_,fun j hj => ?_,fun z hz hc => ?_⟩
    · have e : (ws.length+1)*(2*n) = ws.length*(2*n) + 2*n := by ring
      rw [List.length_cons,e]
      omega
    · rw [v₂ j hj,w₁]
      simp only [List.map_cons,Meter.number]
    rw [k₂ z hz hc,k₁ z hz hc]

/-- The chain of tests runs the body at the capped value `min v (i+k)`, after at most
`k+1` tests. -/
theorem pick_run (row : ℕ → A) (body : ℕ → Cmd A) (v : ℕ) :
    ∀ k i (s s' : Store A) (u : ℕ), i ≤ v →
      (∀ j, i ≤ j → j < i+k → s (row j) = decide (j < v)) →
      Runs (body (min v (i+k))) s s' u →
      ∃ t ≤ k+1, Runs (pickCmd row body i k) s s' (u+t)
  | 0, i, s, s', u, hi, _, r => ⟨0,Nat.zero_le _,by
      rw [Nat.add_zero,min_eq_right hi] at r
      exact r⟩
  | k+1, i, s, s', u, hi, hs, r => by
    by_cases lt : i < v
    · have e : min v (i+1+k) = min v (i+(k+1)) := by rw [Nat.add_assoc,Nat.add_comm 1 k]
      obtain ⟨t,ht,r'⟩ := pick_run row body v k (i+1) s s' u lt
        (fun j h₁ h₂ => hs j (by omega) (by omega)) (by rw [e]; exact r)
      refine ⟨t+1,by omega,(Runs.yes ?_ r').cast (by omega)⟩
      rw [hs i le_rfl (by omega)]
      exact decide_eq_true lt
    · have e : min v (i+(k+1)) = i := by omega
      rw [e] at r
      refine ⟨1,by omega,Runs.no ?_ r⟩
      rw [hs i le_rfl (by omega)]
      exact decide_eq_false lt

end Runs

end ATSPCore.Cells
