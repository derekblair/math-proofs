import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Tokushige34
def hues : List Nat := [0, 1, 2]
def phases (p₀ p₁ p₂ u : Nat) : Nat :=
  if u == 0 then p₀ else if u == 1 then p₁ else p₂
def shift (a b u v rank : Nat) : Nat :=
  if rank == 0 then 0 else if rank == 1 then (a+u)%3 else (b+v)%3
def cellCount (p e u v testedHue : Nat) : Nat :=
  if u == 0 && v == 0 then
    if testedHue == e then 0 else 1
  else if testedHue == (p+2*v)%3 then 2 else 1
def prefixCount (a b p₀ p₁ p₂ e rank hue : Nat) : Nat :=
  (hues.map fun u =>
    (hues.map fun v =>
       cellCount (phases p₀ p₁ p₂ u) e u v ((hue + shift a b u v rank)%3)).sum).sum
def prefixOK (a b p₀ p₁ p₂ e : Nat) : Bool :=
  hues.all fun rank => hues.all fun hue =>
    let n := prefixCount a b p₀ p₁ p₂ e rank hue
    (n == 11 || n == 12)
theorem exactPrefixCheck :
    (hues.all fun a => hues.all fun b => hues.all fun p₀ =>
      hues.all fun p₁ => hues.all fun p₂ => hues.all fun e =>
        e == p₀ || prefixOK a b p₀ p₁ p₂ e) = true := by decide
theorem prefix_kernel (a b p₀ p₁ p₂ e rank hue : Nat)
    (ha : a ∈ hues) (hb : b ∈ hues) (hp₀ : p₀ ∈ hues)
    (hp₁ : p₁ ∈ hues) (hp₂ : p₂ ∈ hues) (he : e ∈ hues) (hne : e ≠ p₀)
    (hr : rank ∈ hues) (hh : hue ∈ hues) :
      prefixCount a b p₀ p₁ p₂ e rank hue = 11 ∨
      prefixCount a b p₀ p₁ p₂ e rank hue = 12 := by
  have h := exactPrefixCheck
  simp only [List.all_eq_true] at h
  have h := h a ha b hb p₀ hp₀ p₁ hp₁ p₂ hp₂ e he
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h
  unfold prefixOK at h
  simp only [List.all_eq_true] at h
  simpa only [Bool.or_eq_true, beq_iff_eq] using h rank hr hue hh
#print axioms prefix_kernel
end Tokushige34
namespace Tokushige34
variable {X R : Type}
def mass (pool : List (X × Nat)) : Nat := (pool.map Prod.snd).sum
def badMass (pool : List (X × Nat)) (bad : X → Bool) : Nat :=
  (pool.map fun (w,m) => if bad w then m else 0).sum
theorem badMass_or_le (pool : List (X × Nat)) (p q : X → Bool) :
    badMass pool (fun w => p w || q w) ≤ badMass pool p + badMass pool q := by
  induction pool with
  | nil => simp [badMass]
  | cons x xs ih =>
    rcases x with ⟨w,n⟩
    cases hp : p w <;> cases hq : q w <;>
      simp [badMass, hp, hq] at * <;> omega
theorem badMass_any_le (pool : List (X × Nat)) (rows : List R) (bad : R → X → Bool) :
    badMass pool (fun w => rows.any (fun r => bad r w)) ≤
      (rows.map fun r => badMass pool (bad r)).sum := by
  induction rows with
  | nil =>
    change badMass pool (fun _ => false) ≤ 0
    unfold badMass
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction pool with
    | nil => simp
    | cons x xs ih => simp [ih]
  | cons r rs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (badMass_or_le pool (bad r) _) (Nat.add_le_add_left ih _)
theorem mass_exists_good (pool : List (X × Nat)) (bad : X → Bool)
    (h : badMass pool bad < mass pool) :
    ∃ w n, (w,n) ∈ pool ∧ 0 < n ∧ bad w = false := by
  induction pool with
  | nil => simp [badMass, mass] at h
  | cons x xs ih =>
    rcases x with ⟨w,n⟩
    by_cases npos : 0 < n
    · cases hbad : bad w
      · exact ⟨w,n,List.mem_cons_self, npos, hbad⟩
      · simp [badMass, mass, hbad] at h
        obtain ⟨u,m,hu,hm,hgood⟩ := ih (by unfold badMass mass; omega)
        exact ⟨u,m,List.mem_cons_of_mem _ hu,hm,hgood⟩
    · have nz : n = 0 := by omega
      simp [badMass, mass, nz] at h
      obtain ⟨u,m,hu,hm,hgood⟩ := ih h
      exact ⟨u,m,List.mem_cons_of_mem _ hu,hm,hgood⟩
theorem sum_bad_le (pool : List (X × Nat)) (rows : List R)
    (bad : R → X → Bool) (bound : R → Nat)
    (hb : ∀ r ∈ rows, badMass pool (bad r) ≤ bound r) :
    (rows.map fun r => badMass pool (bad r)).sum ≤ (rows.map bound).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hb r List.mem_cons_self) (ih fun r hr => hb r (List.mem_cons_of_mem _ hr))
theorem weighted_union_bridge (pool : List (X × Nat)) (rows : List R)
    (bad : R → X → Bool) (bound : R → Nat)
    (hb : ∀ r ∈ rows, badMass pool (bad r) ≤ bound r)
    (h : (rows.map bound).sum < mass pool) :
    ∃ w n, (w,n) ∈ pool ∧ 0 < n ∧ ∀ r ∈ rows, bad r w = false := by
  have g := mass_exists_good pool (fun w => rows.any fun r => bad r w)
      (Nat.lt_of_le_of_lt (Nat.le_trans (badMass_any_le pool rows bad) (sum_bad_le pool rows bad bound hb)) h)
  obtain ⟨w,n,hw,hn,hgood⟩ := g
  refine ⟨w,n,hw,hn,?_⟩
  intro r hr
  cases b : bad r w
  · rfl
  · have yes : rows.any (fun r => bad r w) = true := List.any_eq_true.mpr ⟨r,hr,b⟩
    simp [hgood] at yes
#print axioms weighted_union_bridge
end Tokushige34
namespace Tokushige34
def finalRows : List Nat :=
  [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
def maxima : List Nat := [17810125974,10356406662,5246646102,2363054826,953442795,
  350447832,123077697,41906778,13721691,4208172,1207851,314370,79527,16404,3936,546,144,12,3]
def exactBound (r : Nat) : Nat := maxima[r-4]?.getD 0
abbrev inBand (r a : Nat) : Prop := 12 ≤ a+r ∧ a ≤ 11+r

theorem signedScaledBand (r a : Nat) :
    inBand r a ↔ -(3*(r : Int)) < 3*(a : Int)-34 ∧
      3*(a : Int)-34 < 3*(r : Int) := by unfold inBand; omega

theorem combinedBound : (finalRows.map exactBound).sum = 37264661322 := by decide
theorem gridMass : 1728 * 5184^2 = 46438023168 := by decide
theorem gridSlack : 37264661322 + 9173361846 = 46438023168 := by decide

def suffixBad {X : Type} (count : X → Nat → Nat → Nat) (r : Nat) (w : X) : Bool :=
  hues.any fun h => !(decide (inBand r (count w r h)))

theorem conditional_final_grid {X : Type} (pool : List (X × Nat))
    (count : X → Nat → Nat → Nat)
    (hmass : mass pool = 46438023168)
    (hcounts : ∀ w n, (w,n) ∈ pool → ∀ r h, count w r h ≤ 34)
    (hprefix : ∀ w n, (w,n) ∈ pool → ∀ r, 1 ≤ r → r ≤ 3 →
      ∀ h ∈ hues, inBand r (count w r h))
    (hsuffix : ∀ r ∈ finalRows, badMass pool (suffixBad count r) ≤ exactBound r) :
    ∃ w n, (w,n) ∈ pool ∧ 0 < n ∧ ∀ r, 1 ≤ r → ∀ h ∈ hues,
      inBand r (count w r h) := by
  have cmp : (finalRows.map exactBound).sum < mass pool := by
    rw [combinedBound, hmass]
    decide
  obtain ⟨w,n,hw,hn,hgood⟩ :=
    weighted_union_bridge pool finalRows (suffixBad count) exactBound hsuffix cmp
  refine ⟨w,n,hw,hn,?_⟩
  intro r hr h hh
  by_cases h₃ : r ≤ 3
  · exact hprefix w n hw r hr h₃ h hh
  by_cases h₂₂ : r ≤ 22
  · have hmem : r ∈ finalRows := by
      simp only [finalRows, List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hfalse := hgood r hmem
    unfold suffixBad at hfalse
    by_cases hin : inBand r (count w r h)
    · exact hin
    have ht : hues.any (fun h => !(decide (inBand r (count w r h)))) = true := by
      apply List.any_eq_true.mpr
      exact ⟨h, hh, by simp [hin]⟩
    rw [hfalse] at ht
    contradiction
  · have hl := hcounts w n hw r h
    unfold inBand
    omega
#print axioms conditional_final_grid
end Tokushige34
namespace Tokushige34

def CellWord := Nat → Nat → List Nat

def wordPrefixCount (word : CellWord) (a b rank hue : Nat) : Nat :=
  (hues.map fun u => (hues.map fun v =>
    ((word u v).countP fun symbol => symbol == (hue + shift a b u v rank)%3)).sum).sum

theorem shift_agreement (test hue rowShift : Nat) (ht : test < 3) (hh : hue < 3)
    (hs : rowShift < 3) :
    (test+3-rowShift)%3 = hue ↔ test = (hue+rowShift)%3 := by omega

theorem hue_mem_iff (x : Nat) : x ∈ hues ↔ x < 3 := by
  simp only [hues, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem word_prefix_bridge
    (word : CellWord) (a b p₀ p₁ p₂ e rank hue : Nat)
    (ha : a ∈ hues) (hb : b ∈ hues) (hp₀ : p₀ ∈ hues)
    (hp₁ : p₁ ∈ hues) (hp₂ : p₂ ∈ hues) (he : e ∈ hues) (hne : e ≠ p₀)
    (hr : rank ∈ hues) (hh : hue ∈ hues)
    (hword : ∀ u ∈ hues, ∀ v ∈ hues, ∀ c ∈ hues,
      ((word u v).countP fun symbol => symbol == c) =
        cellCount (phases p₀ p₁ p₂ u) e u v c) :
    inBand (rank+1) (wordPrefixCount word a b rank hue) := by
  have heq : wordPrefixCount word a b rank hue = prefixCount a b p₀ p₁ p₂ e rank hue := by
    unfold wordPrefixCount prefixCount
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    apply hword u hu v hv
    exact (hue_mem_iff _).2 (Nat.mod_lt _ (by decide))
  rw [heq]
  rcases prefix_kernel _ _ _ _ _ _ _ _ ha hb hp₀ hp₁ hp₂ he hne hr hh with h | h
  · rw [h]; unfold inBand; omega
  · rw [h]; unfold inBand; omega

#print axioms word_prefix_bridge
end Tokushige34
namespace Tokushige34
variable {X : Type}

def scoreMass (pool : List (X × Nat)) (f : X → Int) : Int :=
  (pool.map fun (w,n) => (n : Int)*f w).sum

theorem scoreMass_mono (pool : List (X × Nat)) (f g : X → Int)
    (h : ∀ w n, (w,n) ∈ pool → f w ≤ g w) :
    scoreMass pool f ≤ scoreMass pool g := by
  induction pool with
  | nil => simp [scoreMass]
  | cons x xs ih =>
    rcases x with ⟨w,n⟩
    simp only [scoreMass, List.map_cons, List.sum_cons]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (h w n List.mem_cons_self) (by omega))
      (ih fun w n hn => h w n (List.mem_cons_of_mem _ hn))

theorem scoreMass_add (pool : List (X × Nat)) (f g : X → Int) :
    scoreMass pool (fun w => f w + g w) = scoreMass pool f + scoreMass pool g := by
  induction pool with
  | nil => simp [scoreMass]
  | cons x xs ih =>
    rcases x with ⟨w,n⟩
    simp only [scoreMass, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega

theorem scoreMass_scaled_bad (pool : List (X × Nat)) (bad : X → Bool) (k : Int) :
    scoreMass pool (fun w => if bad w then k else 0) = (badMass pool bad : Int) * k := by
  induction pool with
  | nil => simp [scoreMass,badMass]
  | cons x xs ih =>
    rcases x with ⟨w,n⟩
    cases h : bad w <;>
      simp [scoreMass,badMass,h,Int.add_mul] at * <;> omega

theorem separable_majorizer (pool : List (X × Nat)) (bad : X → Bool) (k : Int)
    (f g h : X → Int)
    (hp : ∀ w n, (w,n) ∈ pool → (if bad w then k else 0) ≤ f w+g w+h w) :
    (badMass pool bad : Int)*k ≤ scoreMass pool f + scoreMass pool g + scoreMass pool h := by
  have hh := scoreMass_mono pool (fun w => if bad w then k else 0)
    (fun w => f w+g w+h w) hp
  rw [scoreMass_scaled_bad, scoreMass_add, scoreMass_add] at hh
  exact hh

#print axioms separable_majorizer
end Tokushige34
