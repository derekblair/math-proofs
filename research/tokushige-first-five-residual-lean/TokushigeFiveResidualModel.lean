import Std
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace TokushigeFiveResidual
abbrev Triple := Nat × Nat × Nat
abbrev Stats := Nat × Nat × Nat × Nat × Nat

def comps (n : Nat) : List Triple :=
  (List.range (n+1)).flatMap fun a =>
    (List.range (n-a+1)).map fun b => (a,b,n-a-b)

theorem mem_comps (a b c n : Nat) : (a,b,c) ∈ comps n ↔ a+b+c=n := by
  unfold comps
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,h₁,h₂,h₃⟩
    omega
  · intro h
    exact ⟨a, by omega, b, by omega, rfl, rfl, by omega⟩

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def choose (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def words (a : Triple) : Nat :=
  choose (a.1+a.2.1+a.2.2) a.1 * choose (a.2.1+a.2.2) a.2.1

def finish (k : Nat) (a b : Triple) : Triple :=
  (k+1-a.1-b.1,k-a.2.1-b.2.1,k-a.2.2-b.2.2)

def fitsFirst (k : Nat) (a b : Triple) : Bool :=
  decide (a.1+b.1≤k+1 ∧ a.2.1+b.2.1≤k ∧ a.2.2+b.2.2≤k)

theorem finish_unique (k : Nat) (a b c : Triple)
    (h : a.1+b.1+c.1=k+1 ∧ a.2.1+b.2.1+c.2.1=k ∧ a.2.2+b.2.2+c.2.2=k) :
    fitsFirst k a b = true ∧ finish k a b = c := by
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  rcases c with ⟨c₀,c₁,c₂⟩
  simp only [fitsFirst, finish, decide_eq_true_eq, Prod.mk.injEq] at *
  omega

def shifted (a b c : Triple) : Triple :=
  (a.1+b.2.1+c.2.2, a.2.1+b.2.2+c.1, a.2.2+b.1+c.2.1)

def bad (k r : Nat) (t : Triple) : Bool :=
  let q := fun x => x < k+1-r ∨ k+r < x
  decide (q t.1 ∨ q t.2.1 ∨ q t.2.2)

def sumStats (x y : Stats) : Stats :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2.1+y.2.2.2.1,x.2.2.2.2+y.2.2.2.2)

def boundedComps (n A B C : Nat) : List Triple :=
  let x₀ := n-(B+C)
  (List.range (min n A+1-x₀)).flatMap fun i =>
    let x := x₀+i
    let y₀ := n-x-C
    (List.range (min (n-x) B+1-y₀)).map fun j =>
      let y := y₀+j
      (x,y,n-x-y)

theorem mem_boundedComps (n A B C a b c : Nat) :
    (a,b,c) ∈ boundedComps n A B C ↔ a+b+c=n ∧ a≤A ∧ b≤B ∧ c≤C := by
  simp only [boundedComps, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,ha,hb,hc⟩
    omega
  · rintro ⟨hs,ha,hb,hc⟩
    refine ⟨a-(n-(B+C)), by omega, b-(n-a-C), ?_, ?_, ?_, ?_⟩ <;> omega

def radix : Nat := 2^30

def field (i x : Nat) : Nat := (x / radix^i) % radix

def pack (x : Stats) : Nat :=
  x.1 + radix*x.2.1 + radix^2*x.2.2.1 + radix^3*x.2.2.2.1 + radix^4*x.2.2.2.2
def unpack (x : Nat) : Stats :=
  (field 0 x,field 1 x,field 2 x,field 3 x,field 4 x)

def rowPacked (k : Nat) (m : Triple) : Nat :=
  (boundedComps m.1 (k+1) k k).foldl (fun vals a =>
    (boundedComps m.2.1 (k+1-a.1) (k-a.2.1) (k-a.2.2)).foldl (fun vals b =>
      let c := finish k a b
      let t := shifted a b c
      let w := words a * words b * words c
      vals + w * (1 + (if bad k 2 t then radix else 0) + (if bad k 3 t then radix^2 else 0) +
        (if bad k 4 t then radix^3 else 0) + (if bad k 5 t then radix^4 else 0))) vals) 0

def unionPacked (k : Nat) : Nat :=
  let target := words (k+1,k,k)
  ((comps (3*k+1)).map (rowPacked k)).foldl (fun acc w =>
    (if field 0 w=target then field 0 acc else field 0 acc+1) +
      radix*max (field 1 acc) (3*field 1 w) + radix^2*max (field 2 acc) (3*field 2 w) +
      radix^3*max (field 3 acc) (3*field 3 w) + radix^4*max (field 4 acc) (3*field 4 w)) 0

def unionCert (k : Nat) : Stats := unpack (unionPacked k)

def surviving (k : Nat) : Nat :=
  let d := unionCert k
  3*words (k+1,k,k) - (d.2.1+d.2.2.1+d.2.2.2.1+d.2.2.2.2)


end TokushigeFiveResidual
namespace TokushigeFiveResidual

inductive Digit where
  | a | b | c
  deriving DecidableEq

def allWords : Nat → List (List Digit)
  | 0 => [[]]
  | n+1 => (allWords n).map (Digit.a :: ·) ++
      (allWords n).map (Digit.b :: ·) ++ (allWords n).map (Digit.c :: ·)

def hist : List Digit → Triple
  | [] => (0,0,0)
  | .a::w => ((hist w).1+1,(hist w).2.1,(hist w).2.2)
  | .b::w => ((hist w).1,(hist w).2.1+1,(hist w).2.2)
  | .c::w => ((hist w).1,(hist w).2.1,(hist w).2.2+1)

def literal (n a b c : Nat) : Nat :=
  (allWords n).countP (fun w => decide (hist w=(a,b,c)))

@[simp] theorem hist_eq_iff (w : List Digit) (a b c : Nat) :
    hist w=(a,b,c) ↔ (hist w).1=a ∧ (hist w).2.1=b ∧ (hist w).2.2=c := by
  rcases h : hist w with ⟨x,y,z⟩
  simp [Prod.mk.injEq]

theorem literal_succ (n a b c : Nat) :
    literal (n+1) a b c =
      (if a=0 then 0 else literal n (a-1) b c) +
      (if b=0 then 0 else literal n a (b-1) c) +
      (if c=0 then 0 else literal n a b (c-1)) := by
  cases a <;> cases b <;> cases c <;>
    simp [literal, allWords, hist, List.countP_append, List.countP_map, Function.comp_def,
      Nat.add_assoc] <;> rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem literal_mul_factorials (n a b c : Nat) (h : a+b+c=n) :
    literal n a b c * (fact a * fact b * fact c) = fact n := by
  induction n generalizing a b c with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    subst a;subst b;subst c
    rfl
  | succ n ih =>
    let P := fact a * fact b * fact c
    have h₁ : (if a=0 then 0 else literal n (a-1) b c)*P = a*fact n := by
      dsimp [P]
      cases a with
      | zero => simp
      | succ a =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, fact]
        calc
          _ = (literal n a b c*(fact a*fact b*fact c))*(a+1) := by ac_rfl
          _ = _ := by rw [ih a b c (by omega), Nat.mul_comm]
    have h₂ : (if b=0 then 0 else literal n a (b-1) c)*P = b*fact n := by
      dsimp [P]
      cases b with
      | zero => simp
      | succ b =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, fact]
        calc
          _ = (literal n a b c*(fact a*fact b*fact c))*(b+1) := by ac_rfl
          _ = _ := by rw [ih a b c (by omega), Nat.mul_comm]
    have h₃ : (if c=0 then 0 else literal n a b (c-1))*P = c*fact n := by
      dsimp [P]
      cases c with
      | zero => simp
      | succ c =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, fact]
        calc
          _ = (literal n a b c*(fact a*fact b*fact c))*(c+1) := by ac_rfl
          _ = _ := by rw [ih a b c (by omega), Nat.mul_comm]
    change literal (n+1) a b c * P = fact (n+1)
    rw [literal_succ, Nat.add_mul, Nat.add_mul, h₁,h₂,h₃,
      ← Nat.add_mul, ← Nat.add_mul, h]
    rfl

theorem choose_literal (a b : Nat) : choose (a+b) a = literal (a+b) a b 0 := by
  have h0 : a+b-a=b := by omega
  simp only [choose, show a≤a+b by omega, ite_true, h0]
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (fact_pos a) (fact_pos b))
  have h := literal_mul_factorials (a+b) a b 0 (by omega)
  simpa [fact] using h.symm

theorem literal_eq_words (a b c : Nat) :
    literal (a+b+c) a b c = words (a,b,c) := by
  have h := literal_mul_factorials (a+b+c) a b c rfl
  have h₁ := literal_mul_factorials (a+(b+c)) a (b+c) 0 (by omega)
  have h₂ := literal_mul_factorials (b+c) b c 0 (by omega)
  simp only [fact, Nat.mul_one] at h₁ h₂
  simp only [words, Nat.add_assoc, choose_literal]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c))
  calc
    _ = fact (a+b+c) := by simpa only [Nat.add_assoc] using h
    _ = literal (a+(b+c)) a (b+c) 0 * (fact a * fact (b+c)) := by rw [h₁, Nat.add_assoc]
    _ = literal (a+(b+c)) a (b+c) 0 * literal (b+c) b c 0 * (fact a*fact b*fact c) := by
      rw [← h₂]
      ac_rfl

private theorem sum_indicator_mul {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] (n : Nat) :
    (xs.map (fun x => if p x then n else 0)).sum = xs.countP (fun x => decide (p x)) * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul, ih]
    by_cases hp : p x <;> simp [hp, Nat.add_comm]

def wordTriples (m : Triple) : List (List Digit × List Digit × List Digit) :=
  (allWords m.1).flatMap fun x => (allWords m.2.1).flatMap fun y =>
    (allWords m.2.2).map fun z => (x,y,z)

def fiberPred (a b c : Triple) (w : List Digit × List Digit × List Digit) : Bool :=
  decide (hist w.1 = a) && decide (hist w.2.1 = b) && decide (hist w.2.2 = c)

theorem fiber_weight (m a b c : Triple)
    (ha : a.1+a.2.1+a.2.2=m.1) (hb : b.1+b.2.1+b.2.2=m.2.1)
    (hc : c.1+c.2.1+c.2.2=m.2.2) :
    (wordTriples m).countP (fiberPred a b c) = words a * words b * words c := by
  rcases m with ⟨m₀,m₁,m₂⟩
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  rcases c with ⟨c₀,c₁,c₂⟩
  have hz (x y : List Digit) :
      ((allWords m₂).map (fun z => (x,y,z))).countP
          (fiberPred (a₀,a₁,a₂) (b₀,b₁,b₂) (c₀,c₁,c₂)) =
        (if hist x = (a₀,a₁,a₂) ∧ hist y = (b₀,b₁,b₂) then
          literal m₂ c₀ c₁ c₂ else 0) := by
    rw [List.countP_map]
    unfold literal
    unfold fiberPred
    by_cases h₁ : hist x=(a₀,a₁,a₂) <;> by_cases h₂ : hist y=(b₀,b₁,b₂) <;>
      simp [-hist_eq_iff, Function.comp_def, h₁, h₂]
  have hy (x : List Digit) :
      ((allWords m₁).flatMap (fun y => (allWords m₂).map (fun z => (x,y,z)))).countP
          (fiberPred (a₀,a₁,a₂) (b₀,b₁,b₂) (c₀,c₁,c₂)) =
        (if hist x = (a₀,a₁,a₂) then literal m₁ b₀ b₁ b₂ * literal m₂ c₀ c₁ c₂ else 0) := by
    rw [List.countP_flatMap]
    simp only [Function.comp_def, hz]
    by_cases h₁ : hist x=(a₀,a₁,a₂)
    · simp only [h₁, true_and, ite_true]
      exact sum_indicator_mul (allWords m₁) (fun y => hist y=(b₀,b₁,b₂)) _
    · simp only [h₁, false_and, ite_false]
      induction (allWords m₁) <;> simp_all
  unfold wordTriples
  rw [List.countP_flatMap]
  simp only [Function.comp_def, hy]
  rw [sum_indicator_mul]
  change literal m₀ a₀ a₁ a₂ * (literal m₁ b₀ b₁ b₂ * literal m₂ c₀ c₁ c₂) = _
  change a₀+a₁+a₂=m₀ at ha
  change b₀+b₁+b₂=m₁ at hb
  change c₀+c₁+c₂=m₂ at hc
  rw [← ha, ← hb, ← hc, literal_eq_words, literal_eq_words, literal_eq_words, Nat.mul_assoc]

#print axioms literal_eq_words
#print axioms fiber_weight
end TokushigeFiveResidual
namespace TokushigeFiveResidual

private theorem sum_map_plus {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

private theorem sum_map_zeroNat {α : Type} (l : List α) :
    (l.map (fun _ => (0:Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]

private theorem one_on_key {β : Type} [DecidableEq β] (ys : List β) (key : β)
    (h : ys.Nodup) (hm : key ∈ ys) :
    (ys.map (fun y => if key=y then 1 else 0)).sum = 1 := by
  induction ys with
  | nil => simp at hm
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases he : key=y
    · subst y
      have hz : ∀ z ∈ ys, (if key=z then 1 else 0) = 0 := by
        intro z hz
        apply ite_eq_right
        intro he
        exact hn (he ▸ hz)
      have hmap : ys.map (fun z => if key=z then 1 else 0) = ys.map (fun _ => 0) :=
        List.map_congr_left hz
      simp only [List.map_cons, List.sum_cons, ite_true, hmap]
      rw [sum_map_zeroNat, Nat.add_zero]
    · have hm' : key ∈ ys := (List.mem_cons.mp hm).resolve_left he
      simp [he, ih ht hm']

theorem count_partition {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (f : α → β) (p : α → Bool) (hy : ys.Nodup)
    (hcover : ∀ x ∈ xs, p x = true → f x ∈ ys) :
    xs.countP p = (ys.map fun y => xs.countP (fun x => p x && decide (f x = y))).sum := by
  induction xs with
  | nil =>
    simp only [List.countP_nil]
    rw [sum_map_zeroNat]
  | cons x xs ih =>
    have hc : ∀ z ∈ xs, p z=true → f z ∈ ys := by
      intro z hz hz'
      exact hcover z (List.mem_cons_of_mem x hz) hz'
    simp only [List.countP_cons]
    rw [sum_map_plus, ← ih hc]
    by_cases hp : p x=true
    · have hm := hcover x (by simp) hp
      simp only [hp, Bool.true_and, decide_eq_true_eq, ite_true]
      rw [one_on_key ys (f x) hy hm]
    · have hp' : p x=false := (Bool.not_eq_true _).mp hp
      simp only [hp', Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [sum_map_zeroNat, Nat.add_zero]

theorem hist_card (w : List Digit) : (hist w).1 + (hist w).2.1 + (hist w).2.2=w.length := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp only [hist,List.length_cons] <;> omega

theorem allWords_length (n : Nat) (w : List Digit) (h : w ∈ allWords n) :
    w.length=n := by
  induction n generalizing w with
  | zero => simpa [allWords] using h
  | succ n ih =>
    simp only [allWords, List.mem_append, List.mem_map] at h
    rcases h with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩ <;> simp [ih v hv]

#print axioms count_partition
end TokushigeFiveResidual
namespace TokushigeFiveResidual

theorem boundedComps_nodup (n A B C : Nat) : (boundedComps n A B C).Nodup := by
  unfold boundedComps
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro j t hne he
    have hy := congrArg (fun z : Triple => z.2.1) he
    simp only at hy
    exact hne (by omega)
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j hij x hx y hy he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    have h := congrArg (fun z : Triple => z.1) he
    simp only at h
    exact hij (by omega)

def keys (k : Nat) (m : Triple) : List (Triple × Triple) :=
  (boundedComps m.1 (k+1) k k).flatMap fun a =>
    (boundedComps m.2.1 (k+1-a.1) (k-a.2.1) (k-a.2.2)).map fun b => (a,b)

theorem keys_nodup (k : Nat) (m : Triple) : (keys k m).Nodup := by
  unfold keys
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (boundedComps_nodup _ _ _ _)
    intro x y hn he
    exact hn (congrArg Prod.snd he)
  · apply List.Pairwise.imp _ (boundedComps_nodup _ _ _ _)
    intro a b hn x hx y hy he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact hn (congrArg Prod.fst he)

theorem mem_keys (k : Nat) (m a b : Triple) :
    (a,b) ∈ keys k m ↔
      a.1+a.2.1+a.2.2=m.1 ∧ b.1+b.2.1+b.2.2=m.2.1 ∧
      a.1+b.1≤k+1 ∧ a.2.1+b.2.1≤k ∧ a.2.2+b.2.2≤k := by
  unfold keys
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha,b',hb,rfl,rfl⟩
    rcases a' with ⟨a₀,a₁,a₂⟩
    rcases b' with ⟨b₀,b₁,b₂⟩
    rw [mem_boundedComps] at ha hb
    simp only at ha hb ⊢
    omega
  · rintro ⟨ha,hb,h0,h1,h2⟩
    rcases a with ⟨a₀,a₁,a₂⟩
    rcases b with ⟨b₀,b₁,b₂⟩
    refine ⟨(a₀,a₁,a₂),?_,(b₀,b₁,b₂),?_,rfl,rfl⟩ <;>
      rw [mem_boundedComps] <;> simp only at * <;> omega

def anchor (k : Nat) (a b c : Triple) : Prop :=
  a.1+b.1+c.1=k+1 ∧ a.2.1+b.2.1+c.2.1=k ∧ a.2.2+b.2.2+c.2.2=k
instance (k : Nat) (a b c : Triple) : Decidable (anchor k a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem complete_table (k : Nat) (m a b : Triple) (hm : m.1+m.2.1+m.2.2=3*k+1)
    (hk : (a,b) ∈ keys k m) :
    let c := finish k a b
    anchor k a b c ∧ a.1+a.2.1+a.2.2=m.1 ∧ b.1+b.2.1+b.2.2=m.2.1 ∧ c.1+c.2.1+c.2.2=m.2.2 := by
  have hh := (mem_keys k m a b).mp hk
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  simp only [anchor,finish] at ⊢
  simp only at hh
  omega

private theorem wordTriple_hist_sums (m : Triple) (w : List Digit × List Digit × List Digit)
    (hw : w ∈ wordTriples m) :
    (hist w.1).1 + (hist w.1).2.1 + (hist w.1).2.2 = m.1 ∧
    (hist w.2.1).1 + (hist w.2.1).2.1 + (hist w.2.1).2.2 = m.2.1 ∧
    (hist w.2.2).1 + (hist w.2.2).2.1 + (hist w.2.2).2.2 = m.2.2 := by
  simp only [wordTriples, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := hw
  exact ⟨(hist_card x).trans (allWords_length _ x hx),
    (hist_card y).trans (allWords_length _ y hy), (hist_card z).trans (allWords_length _ z hz)⟩

def wordKey (w : List Digit × List Digit × List Digit) : Triple × Triple :=
  (hist w.1,hist w.2.1)

def groupedBad (k : Nat) (p : Triple → Bool) (w : List Digit × List Digit × List Digit) : Bool :=
  decide (anchor k (hist w.1) (hist w.2.1) (hist w.2.2)) &&
    p (shifted (hist w.1) (hist w.2.1) (hist w.2.2))

def termWeight (k : Nat) (p : Triple → Bool) (key : Triple × Triple) : Nat :=
  let (a,b) := key
  let c := finish k a b
  if p (shifted a b c) then words a * words b * words c else 0

theorem grouped_count_table (k : Nat) (m : Triple) (hm : m.1+m.2.1+m.2.2=3*k+1)
    (p : Triple → Bool) :
    (wordTriples m).countP (groupedBad k p) = ((keys k m).map (termWeight k p)).sum := by
  rw [count_partition (wordTriples m) (keys k m) wordKey (groupedBad k p) (keys_nodup _ _)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro key hk
    rcases key with ⟨a,b⟩
    have ht := complete_table k m a b hm hk
    let c := finish k a b
    change anchor k a b c ∧ _ at ht
    have eqFiber : (wordTriples m).countP (fun w =>
        groupedBad k p w && decide (wordKey w = (a,b))) =
        (wordTriples m).countP (fun w =>
          p (shifted a b c) && fiberPred a b c w) := by
      apply List.countP_congr
      intro w _
      simp only [groupedBad, wordKey, fiberPred, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hv,hp⟩,ha,hb⟩
        rw [ha,hb] at hv hp
        have hc : hist w.2.2=c := (finish_unique _ _ _ _ hv).2.symm
        rw [hc] at hp
        exact ⟨hp,⟨ha,hb⟩,hc⟩
      · rintro ⟨hp,⟨ha,hb⟩,hc⟩
        exact ⟨⟨by rw [ha,hb,hc]; exact ht.1,
          by rwa [ha,hb,hc]⟩,ha,hb⟩
    rw [eqFiber]
    change _ = if p (shifted a b c) then _ else _
    cases hh : p (shifted a b c)
    · simp
    · simpa [hh] using fiber_weight m a b c ht.2.1 ht.2.2.1 ht.2.2.2
  · intro w hw hp
    have hsum := wordTriple_hist_sums m w hw
    simp only [groupedBad, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha := hp.1
    unfold anchor at ha
    apply (mem_keys _ _ _ _).mpr
    refine ⟨hsum.1,hsum.2.1,?_,?_,?_⟩ <;> omega

#print axioms grouped_count_table
end TokushigeFiveResidual
namespace TokushigeFiveResidual
abbrev Scores := Triple × Triple

def plusTriple (a b : Triple) : Triple :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def plusScores (a b : Scores) : Scores :=
  (plusTriple a.1 b.1,plusTriple a.2 b.2)

def zScores : Scores := ((0,0,0),(0,0,0))

theorem plusTriple_assoc (a b c : Triple) :
    plusTriple (plusTriple a b) c = plusTriple a (plusTriple b c) := by
  simp [plusTriple,Nat.add_assoc]

theorem plusScores_assoc (a b c : Scores) :
    plusScores (plusScores a b) c = plusScores a (plusScores b c) := by
  simp [plusScores,plusTriple_assoc]

theorem plusTriple_comm (a b : Triple) : plusTriple a b = plusTriple b a := by
  simp [plusTriple,Nat.add_comm]

theorem plusScores_comm (a b : Scores) : plusScores a b = plusScores b a := by
  simp [plusScores,plusTriple_comm]

def single : Digit → Triple
  | .a => (1,0,0)
  | .b => (0,1,0)
  | .c => (0,0,1)

def relative : Digit → Digit → Digit
  | .a,x => x
  | .b,.a => .c
  | .b,.b => .a
  | .b,.c => .b
  | .c,.a => .b
  | .c,.b => .c
  | .c,.c => .a

def increment (d x : Digit) : Scores := (single x,single (relative d x))

def wordScores : List Digit → List Digit → Scores
  | d::ds,x::xs => plusScores (increment d x) (wordScores ds xs)
  | _,_ => zScores

def sumMeasure (f : Scores → Nat) : List Digit → Scores → Nat
  | [],v => f v
  | d::ds,v =>
    sumMeasure f ds (plusScores v (increment d .a)) +
    sumMeasure f ds (plusScores v (increment d .b)) +
    sumMeasure f ds (plusScores v (increment d .c))

theorem scores_swap (s a b : Scores) :
    plusScores (plusScores s a) b = plusScores (plusScores s b) a := by
  rw [plusScores_assoc,plusScores_assoc,plusScores_comm a b]

theorem sumMeasure_perm (f : Scores → Nat) {d e : List Digit} (hp : d.Perm e) :
    ∀ s, sumMeasure f d s = sumMeasure f e s := by
  induction hp with
  | nil => intro s; rfl
  | cons x hp ih => intro s; simp only [sumMeasure,ih]
  | swap x y e =>
    intro s
    simp only [sumMeasure]
    simp only [scores_swap s (increment y .a), scores_swap s (increment y .b), scores_swap s (increment y .c)]
    ac_rfl
  | trans hp hq ih₁ ih₂ => intro s; exact (ih₁ s).trans (ih₂ s)

theorem sumMeasure_words (f : Scores → Nat) (d : List Digit) (s : Scores) :
    sumMeasure f d s =
      ((allWords d.length).map (fun w => f (plusScores s (wordScores d w)))).sum := by
  induction d generalizing s with
  | nil => simp [sumMeasure,allWords,wordScores,zScores,plusScores,plusTriple]
  | cons x xs ih =>
    simp only [sumMeasure,ih,List.length_cons,allWords,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,wordScores,plusScores_assoc,Nat.add_assoc]

theorem wordScores_append (d e x y : List Digit) (h : d.length=x.length) :
    wordScores (d++e) (x++y) = plusScores (wordScores d x) (wordScores e y) := by
  induction d generalizing x with
  | nil =>
    have hx : x=[] := List.length_eq_zero_iff.mp h.symm
    subst x
    simp [wordScores,zScores,plusScores,plusTriple]
  | cons d ds ih =>
    cases x with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,wordScores,ih xs h,plusScores_assoc]

theorem hist_cons (d : Digit) (w : List Digit) : hist (d::w) = plusTriple (single d) (hist w) := by
  cases d <;> simp [hist,single,plusTriple,Nat.add_comm]

def rotateHist : Digit → Triple → Triple
  | .a,a => a
  | .b,a => (a.2.1,a.2.2,a.1)
  | .c,a => (a.2.2,a.1,a.2.1)

theorem rotate_single (d x : Digit) (h : Triple) :
    rotateHist d (plusTriple (single x) h) =
      plusTriple (single (relative d x)) (rotateHist d h) := by
  cases d <;> cases x <;> rfl

theorem wordScores_uniform (d : Digit) (n : Nat) (w : List Digit) (h : w.length=n) :
    wordScores (List.replicate n d) w = (hist w,rotateHist d (hist w)) := by
  subst n
  induction w with
  | nil => cases d <;> rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,wordScores,ih,hist_cons,rotate_single]
    rfl

#print axioms sumMeasure_perm
#print axioms sumMeasure_words
#print axioms wordScores_uniform
end TokushigeFiveResidual
namespace TokushigeFiveResidual

def groupedLabels (m : Triple) : List Digit :=
  List.replicate m.1 .a ++ List.replicate m.2.1 .b ++ List.replicate m.2.2 .c

theorem labels_perm_grouped (d : List Digit) : d.Perm (groupedLabels (hist d)) := by
  induction d with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    apply (ih.cons x).trans
    cases x
    · simp [hist,groupedLabels,List.replicate_succ]
    · simpa [hist,groupedLabels,List.replicate_succ] using
        (List.perm_middle (a := Digit.b)
          (l₁ := List.replicate (hist xs).1 .a)
          (l₂ := List.replicate (hist xs).2.1 .b ++ List.replicate (hist xs).2.2 .c)).symm
    · simpa [hist,groupedLabels,List.replicate_succ,← List.append_assoc] using
        (List.perm_middle (a := Digit.c)
          (l₁ := List.replicate (hist xs).1 .a ++ List.replicate (hist xs).2.1 .b)
          (l₂ := List.replicate (hist xs).2.2 .c)).symm

theorem allWords_add (n m : Nat) :
    allWords (n+m) = (allWords n).flatMap (fun x => (allWords m).map (fun y => x++y)) := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega, allWords, ih]
    simp [allWords,List.map_flatMap,List.flatMap_map,List.flatMap_append,List.map_map,Function.comp_def]

def concatThree (w : List Digit × List Digit × List Digit) : List Digit :=
  w.1 ++ w.2.1 ++ w.2.2

theorem allWords_to_triples (m : Triple) :
    allWords ((groupedLabels m).length) = (wordTriples m).map concatThree := by
  rcases m with ⟨a,b,c⟩
  simp only [groupedLabels,List.length_append,List.length_replicate]
  rw [Nat.add_assoc, allWords_add, allWords_add]
  simp [wordTriples,concatThree,List.map_flatMap,List.map_map,Function.comp_def,List.append_assoc]

theorem wordScores_grouped (m : Triple) (w : List Digit × List Digit × List Digit)
    (hw : w ∈ wordTriples m) :
    wordScores (groupedLabels m) (concatThree w) =
      (plusTriple (hist w.1) (plusTriple (hist w.2.1) (hist w.2.2)),
        shifted (hist w.1) (hist w.2.1) (hist w.2.2)) := by
  simp only [wordTriples, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := hw
  simp only [groupedLabels,concatThree,List.append_assoc]
  rw [wordScores_append _ _ _ _ (by rw [List.length_replicate,allWords_length _ _ hx]),
    wordScores_append _ _ _ _ (by rw [List.length_replicate,allWords_length _ _ hy]),
    wordScores_uniform _ _ _ (allWords_length _ _ hx), wordScores_uniform _ _ _ (allWords_length _ _ hy),
    wordScores_uniform _ _ _ (allWords_length _ _ hz)]
  simp [plusScores,plusTriple,shifted,rotateHist,Nat.add_assoc]

def rowTest (k : Nat) (p : Triple → Bool) (s : Scores) : Bool :=
  decide (s.1=(k+1,k,k)) && p s.2

def rowWordCount (d : List Digit) (k : Nat) (p : Triple → Bool) : Nat :=
  (allWords d.length).countP (fun w => rowTest k p (wordScores d w))

private theorem count_as_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun w => if p w then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

theorem rowWordCount_perm {d e : List Digit} (π : d.Perm e) (k : Nat) (p : Triple → Bool) :
    rowWordCount d k p = rowWordCount e k p := by
  have h (d : List Digit) :
      rowWordCount d k p = sumMeasure (fun s => if rowTest k p s then 1 else 0) d zScores := by
    rw [sumMeasure_words]
    simp [rowWordCount,count_as_sum,plusScores,plusTriple,zScores]
  rw [h,h]
  exact sumMeasure_perm _ π _

theorem rowWordCount_grouped (m : Triple) (k : Nat) (p : Triple → Bool) :
    rowWordCount (groupedLabels m) k p = (wordTriples m).countP (groupedBad k p) := by
  unfold rowWordCount
  rw [allWords_to_triples,List.countP_map]
  apply List.countP_congr
  intro w hw
  rw [Function.comp_apply,wordScores_grouped m w hw]
  simp [rowTest,groupedBad,anchor,plusTriple,Prod.mk.injEq,Nat.add_assoc]

theorem rowWordCount_table (d : List Digit) (k : Nat) (p : Triple → Bool)
    (hd : d.length=3*k+1) :
    rowWordCount d k p = ((keys k (hist d)).map (termWeight k p)).sum := by
  rw [rowWordCount_perm (labels_perm_grouped d),rowWordCount_grouped,
    grouped_count_table _ _ ((hist_card d).trans hd)]

#print axioms rowWordCount_table
end TokushigeFiveResidual

set_option maxHeartbeats 250000
namespace TokushigeFiveResidual

private theorem fold_sum_map {α : Type} (xs : List α) (f : α → Nat) (z : Nat) :
    xs.foldl (fun a x => a+f x) z = z+(xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons,ih,Nat.add_assoc]

private theorem sum_flatMap_table {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem sum_map_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => c*f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

def scorePack (k : Nat) (key : Triple × Triple) : Nat :=
  termWeight k (fun _ => true) key +
    radix*termWeight k (bad k 2) key + radix^2*termWeight k (bad k 3) key +
    radix^3*termWeight k (bad k 4) key + radix^4*termWeight k (bad k 5) key

private theorem swap_mask (p : Bool) (u v : Nat) :
    u*(if p then v else 0) = v*(if p then u else 0) := by
  cases p <;> simp [Nat.mul_comm]

private theorem scorePack_mul (k : Nat) (a b : Triple) :
    scorePack k (a,b) =
      let c := finish k a b
      let t := shifted a b c
      let w := words a*words b*words c
      w*(1 + (if bad k 2 t then radix else 0) + (if bad k 3 t then radix^2 else 0) +
        (if bad k 4 t then radix^3 else 0) + (if bad k 5 t then radix^4 else 0)) := by
  simp only [scorePack,termWeight,ite_true,Nat.mul_add,Nat.mul_one, swap_mask]

theorem rowPacked_sum (k : Nat) (m : Triple) :
    rowPacked k m = ((keys k m).map (scorePack k)).sum := by
  unfold rowPacked keys
  simp only [← scorePack_mul]
  rw [sum_flatMap_table]
  simp only [List.map_map,Function.comp_def]
  have h (l : List Triple) (z : Nat) : l.foldl (fun vals a =>
      (boundedComps m.2.1 (k+1-a.1) (k-a.2.1) (k-a.2.2)).foldl
        (fun vals b => vals + scorePack k (a,b)) vals) z =
      z+(l.map (fun a => ((boundedComps m.2.1 (k+1-a.1) (k-a.2.1) (k-a.2.2)).map
        (fun b => scorePack k (a,b))).sum)).sum := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
      rw [fold_sum_map,Nat.add_assoc]
  simpa only [Nat.zero_add] using h (boundedComps m.1 (k+1) k k) 0

def actualStats (k : Nat) (d : List Digit) : Stats :=
  (rowWordCount d k (fun _ => true), rowWordCount d k (bad k 2),
    rowWordCount d k (bad k 3), rowWordCount d k (bad k 4), rowWordCount d k (bad k 5))

theorem rowPacked_actual (k : Nat) (d : List Digit) (hd : d.length=3*k+1) :
    rowPacked k (hist d) = pack (actualStats k d) := by
  rw [rowPacked_sum]
  unfold scorePack pack actualStats
  simp only [rowWordCount_table d k _ hd, sum_map_plus,sum_map_mul]

theorem allWords_card (n : Nat) : (allWords n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allWords,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

private theorem rowWordCount_le (d : List Digit) (k : Nat) (p : Triple → Bool)
    (hk : k≤5) (hd : d.length=3*k+1) : rowWordCount d k p < radix := by
  apply Nat.lt_of_le_of_lt List.countP_le_length
  rw [allWords_card]
  have h : d.length ≤ 16 := by omega
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h)
  decide

private theorem pack_chain (a b c d e : Nat) :
    pack (a,b,c,d,e) = a+radix*(b+radix*(c+radix*(d+radix*e))) := by
  simp only [pack,Nat.mul_add,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

private theorem field_zero (x y : Nat) (hx : x<radix) : field 0 (x+radix*y)=x := by
  simp [field,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private theorem field_succ (i x y : Nat) (hx : x<radix) :
    field (i+1) (x+radix*y)=field i y := by
  unfold field
  rw [Nat.pow_succ, Nat.mul_comm (radix^i) radix,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt hx,Nat.zero_add]

theorem pack_actual_unpacked (d : List Digit) (k : Nat) (hk : k ≤ 5) (hd : d.length=3*k+1) :
    unpack (rowPacked k (hist d)) = actualStats k d := by
  rw [rowPacked_actual k d hd]
  unfold actualStats
  rw [pack_chain]
  simp only [unpack]
  have h (p) := rowWordCount_le d k p hk hd
  simp only [field_zero _ _ (h _),field_succ _ _ _ (h _) ]
  rw [show field 0 (rowWordCount d k (bad k 5)) = rowWordCount d k (bad k 5) by
    simp [field,Nat.mod_eq_of_lt (h _)]]

#print axioms rowPacked_actual
#print axioms pack_actual_unpacked
end TokushigeFiveResidual
namespace TokushigeFiveResidual

theorem wordScores_first (d w : List Digit) (h : d.length=w.length) :
    (wordScores d w).1 = hist w := by
  induction d generalizing w with
  | nil =>
    have hw : w=[] := List.length_eq_zero_iff.mp h.symm
    subst w
    rfl
  | cons d ds ih =>
    cases w with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [wordScores,plusScores,increment,hist_cons,ih xs h]

theorem anchorWordCount (d : List Digit) (k : Nat) (hd : d.length=3*k+1) :
    rowWordCount d k (fun _ => true) = words (k+1,k,k) := by
  have hn : k+1+k+k=d.length := by omega
  rw [← literal_eq_words, hn]
  apply List.countP_congr
  intro w hw
  have hw' := allWords_length _ w hw
  unfold rowTest
  simp only [Bool.and_true,wordScores_first d w hw'.symm]

private theorem count_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x=true → q x=true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy hpy => h y (List.mem_cons_of_mem _ hy) hpy)
    simp only [List.countP_cons]
    apply Nat.add_le_add ht
    by_cases hp : p x=true
    · simp [hp,h x (by simp) hp]
    · simp [hp]

private theorem count_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p+l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hb : (if (p x || q x)=true then 1 else 0) ≤
        (if p x=true then 1 else 0)+(if q x=true then 1 else 0) := by
      cases p x <;> cases q x <;> decide
    omega

/-- Two forms of the same residual cover test: literal words and four-word Boole upper bound. -/
theorem residual_exists_of_bounds (k : Nat) (d₁ d₂ d₃ d₄ : List Digit)
    (h₁ : d₁.length=3*k+1) (h₂ : d₂.length=3*k+1)
    (h₃ : d₃.length=3*k+1) (h₄ : d₄.length=3*k+1)
    (hs : rowWordCount d₁ k (bad k 2) + rowWordCount d₂ k (bad k 3) +
          rowWordCount d₃ k (bad k 4) + rowWordCount d₄ k (bad k 5) < words (k+1,k,k)) :
    ∃ w ∈ allWords (3*k+1), hist w=(k+1,k,k) ∧
      bad k 2 (wordScores d₁ w).2=false ∧ bad k 3 (wordScores d₂ w).2=false ∧
      bad k 4 (wordScores d₃ w).2=false ∧ bad k 5 (wordScores d₄ w).2=false := by
  classical
  let l := allWords (3*k+1)
  let g := fun w : List Digit => decide (hist w=(k+1,k,k))
  let f₁ := fun w => rowTest k (bad k 2) (wordScores d₁ w)
  let f₂ := fun w => rowTest k (bad k 3) (wordScores d₂ w)
  let f₃ := fun w => rowTest k (bad k 4) (wordScores d₃ w)
  let f₄ := fun w => rowTest k (bad k 5) (wordScores d₄ w)
  have he₁ : l.countP f₁ = rowWordCount d₁ k (bad k 2) := by simp [l,f₁,rowWordCount,h₁]
  have he₂ : l.countP f₂ = rowWordCount d₂ k (bad k 3) := by simp [l,f₂,rowWordCount,h₂]
  have he₃ : l.countP f₃ = rowWordCount d₃ k (bad k 4) := by simp [l,f₃,rowWordCount,h₃]
  have he₄ : l.countP f₄ = rowWordCount d₄ k (bad k 5) := by simp [l,f₄,rowWordCount,h₄]
  have hg : l.countP g = words (k+1,k,k) := by
    have hn : 3*k+1=k+1+k+k := by omega
    simpa only [l,g,literal,hn] using literal_eq_words (k+1) k k
  apply Classical.byContradiction
  intro hno
  have hall : ∀ w ∈ l, g w=true → (f₁ w || f₂ w || f₃ w || f₄ w)=true := by
    intro w hw hwg
    have he : w.length=3*k+1 := allWords_length _ _ hw
    have hws : hist w=(k+1,k,k) := of_decide_eq_true hwg
    simp only [f₁,f₂,f₃,f₄,rowTest,wordScores_first _ _ (h₁.trans he.symm),
      wordScores_first _ _ (h₂.trans he.symm),wordScores_first _ _ (h₃.trans he.symm),
      wordScores_first _ _ (h₄.trans he.symm),hws,decide_true, Bool.true_and]
    apply Classical.byContradiction
    intro hbad
    have hh : ∀ (x y z t : Bool), (x || y || z || t)≠true →
        x=false ∧ y=false ∧ z=false ∧ t=false := by decide
    exact hno ⟨w,hw,hws,hh _ _ _ _ hbad⟩
  have hu := count_mono l g _ hall
  have hu₂ := count_or_le l f₁ f₂
  have hu₃ := count_or_le l (fun w => f₁ w || f₂ w) f₃
  have hu₄ := count_or_le l (fun w => f₁ w || f₂ w || f₃ w) f₄
  simp only [he₁,he₂,he₃,he₄] at hu₂ hu₃ hu₄
  rw [hg] at hu
  omega

#print axioms residual_exists_of_bounds
end TokushigeFiveResidual
namespace TokushigeFiveResidual
/-- Raw bounds for the fixed orientation of the first histogram. The three
cyclic copies of that histogram are not needed for existence. -/
def ceilings : Nat → Stats
  | 0 => (0,0,0,0,0)
  | 1 => (0,1,0,0,0)
  | 2 => (0,59,7,1,0)
  | 3 => (0,1713,480,66,9)
  | 4 => (0,44679,17463,4263,667)
  | _ => (0,1133483,533508,177208,40708)

def certifyRow (k w : Nat) : Bool :=
  let D := ceilings k
  decide (field 0 w = words (k+1,k,k) ∧ field 1 w ≤ D.2.1 ∧ field 2 w ≤ D.2.2.1 ∧
    field 3 w ≤ D.2.2.2.1 ∧ field 4 w ≤ D.2.2.2.2)

def checked (k : Nat) : Bool :=
  ((comps (3*k+1)).map (rowPacked k)).all (certifyRow k)

theorem checked_actual (k : Nat) (d : List Digit) (hk : k≤5) (hd : d.length=3*k+1)
    (hcert : checked k=true) :
    rowWordCount d k (bad k 2) ≤ (ceilings k).2.1 ∧
    rowWordCount d k (bad k 3) ≤ (ceilings k).2.2.1 ∧
    rowWordCount d k (bad k 4) ≤ (ceilings k).2.2.2.1 ∧
    rowWordCount d k (bad k 5) ≤ (ceilings k).2.2.2.2 := by
  have hm : hist d ∈ comps (3*k+1) := by
    rcases he : hist d with ⟨a,b,c⟩
    exact (mem_comps a b c _).mpr (by simpa only [he] using (hist_card d).trans hd)
  have hw := (List.all_eq_true.mp hcert) (rowPacked k (hist d))
    (List.mem_map.mpr ⟨hist d,hm,rfl⟩)
  simp only [certifyRow, decide_eq_true_eq] at hw
  have hv := pack_actual_unpacked d k hk hd
  unfold unpack actualStats at hv
  simp only [Prod.mk.injEq] at hv
  rw [hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2] at hw
  exact hw.2

theorem ceilings_pos (k : Nat) (hk : k≤5) :
    let D := ceilings k
    D.2.1+D.2.2.1+D.2.2.2.1+D.2.2.2.2 < words (k+1,k,k) := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem residual_exists_of_checked (k : Nat) (hk : k ≤ 5) (hc : checked k=true)
    (d₁ d₂ d₃ d₄ : List Digit)
    (h₁ : d₁.length=3*k+1) (h₂ : d₂.length=3*k+1)
    (h₃ : d₃.length=3*k+1) (h₄ : d₄.length=3*k+1) :
    ∃ w ∈ allWords (3*k+1), hist w=(k+1,k,k) ∧
      bad k 2 (wordScores d₁ w).2=false ∧ bad k 3 (wordScores d₂ w).2=false ∧
      bad k 4 (wordScores d₃ w).2=false ∧ bad k 5 (wordScores d₄ w).2=false := by
  apply residual_exists_of_bounds k d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄
  have v₁ := (checked_actual k d₁ hk h₁ hc).1
  have v₂ := (checked_actual k d₂ hk h₂ hc).2.1
  have v₃ := (checked_actual k d₃ hk h₃ hc).2.2.1
  have v₄ := (checked_actual k d₄ hk h₄ hc).2.2.2
  have hp := ceilings_pos k hk
  dsimp only at hp
  omega

#print axioms residual_exists_of_checked
end TokushigeFiveResidual
