import MathProofs.CompressedJump.Power

/-!
# Checking a whole greedy power from at most four copies

The available types and the last type govern eligibility. For fixed
residue in a nonterminal copy, pairwise depth differences are affine in
the copy index. The extreme interior copies therefore suffice.
-/
namespace CompressedJump.Batch

variable {α : Type*}

structure Keys (α : Type*) where
  bottom : α → Nat
  tie : α → α → Prop

def Active [PartialOrder α] (r : α → Int) (a : α) :=
  0 < r a ∧ ∀ b, b < a → r b = 0

/-- Both keys use the depth plus one, cancelling the common offset. -/
def Leads (k : Keys α) (r : α → Int) (a b : α) :=
  k.bottom b + r b < k.bottom a + r a ∨
  (k.bottom b + r b = k.bottom a + r a ∧ k.tie b a)

def Choice [PartialOrder α] [DecidableLE α] (k : Keys α) (p : Option α)
    (r : α → Int) (a : α) :=
  Active r a ∧ ∀ b, Active r b →
    edge p b < edge p a ∨ (edge p b = edge p a ∧ Leads k r a b)

variable [DecidableEq α]

def spend (r : α → Int) (s : List α) (x : α) := r x - (s.count x : Int)

def shift (r : α → Int) (w : List α) (i : Nat) (x : α) :=
  r x - (i : Int) * (w.count x : Int)

theorem spend_append (r : α → Int) (u v : List α) :
    spend r (u ++ v) = spend (spend r u) v := by
  funext x; simp only [spend,List.count_append,Int.natCast_add]; omega

theorem spend_copies (r : α → Int) (w : List α) (n : Nat) :
    spend r (copies w n) = shift r w n := by
  funext x; simp [spend,shift,copies_count]

theorem affine (u v A B : Int) (t : Prop) {i j m : Nat} (ij : i ≤ j) (jm : j ≤ m)
    (f : Nat → Prop) (spec : ∀ k, f k ↔
      u - (k : Int)*A < v - (k : Int)*B ∨ (u - (k : Int)*A = v - (k : Int)*B ∧ t))
    (hi : f i) (hm : f m) : f j := by
  rw [spec] at hi hm ⊢
  by_cases le : A ≤ B
  · have h := Int.mul_le_mul_of_nonneg_right
      (show (j : Int) ≤ m by omega) (show 0 ≤ B - A by omega)
    rw [Int.mul_sub,Int.mul_sub] at h
    rcases hm with hm | ⟨eq,ht⟩
    · exact .inl (by omega)
    by_cases eq' : u - j*A = v - j*B
    · exact .inr ⟨eq',ht⟩
    · exact .inl (by omega)
  · have h := Int.mul_le_mul_of_nonneg_right
      (show (i : Int) ≤ j by omega) (show 0 ≤ A - B by omega)
    rw [Int.mul_sub,Int.mul_sub] at h
    rcases hi with hi | ⟨eq,ht⟩
    · exact .inl (by omega)
    by_cases eq' : u - j*A = v - j*B
    · exact .inr ⟨eq',ht⟩
    · exact .inl (by omega)

theorem leads_between (k : Keys α) (r : α → Int) (w : List α) (a b : α)
    {i j m : Nat} (ij : i ≤ j) (jm : j ≤ m)
    (hi : Leads k (shift r w i) a b) (hm : Leads k (shift r w m) a b) :
    Leads k (shift r w j) a b :=
  affine (k.bottom b + r b) (k.bottom a + r a) (w.count b) (w.count a) (k.tie b a)
    ij jm (fun z => Leads k (shift r w z) a b)
    (by intro z; simp only [Leads,shift,Int.add_sub_assoc]) hi hm

variable [PartialOrder α] [DecidableLE α]

/-- The uncompressed trace specification. -/
def Run (k : Keys α) (p : Option α) (r : α → Int) : List α → Prop
  | [] => True
  | x :: s => Choice k p r x ∧ Run k (some x) (spend r [x]) s

theorem run_append (k : Keys α) (p : Option α) (r : α → Int) (u v : List α) :
    Run k p r (u ++ v) ↔ Run k p r u ∧ Run k (last p u) (spend r u) v := by
  induction u generalizing p r with
  | nil =>
    have e : spend r [] = r := by funext; simp [spend]
    simp [Run,last,e]
  | cons x s ih =>
    have e := spend_append r [x] s
    rw [List.singleton_append] at e
    rw [List.cons_append,Run,Run,ih,e,last,and_assoc]

theorem run_copies (k : Keys α) (p : Option α) (r : α → Int) (w : List α) (n : Nat) :
    Run k p r (copies w (n+1)) ↔ Run k p r w ∧
      ∀ i, 1 ≤ i → i ≤ n → Run k (last p w) (shift r w i) w := by
  induction n with
  | zero =>
    rw [copies,copies,List.nil_append]
    exact ⟨fun h => ⟨h,fun i lo hi => by omega⟩,fun h => h.1⟩
  | succ n ih =>
    rw [show copies w (n+1+1) = copies w (n+1) ++ w by rfl,run_append,
      last_copies,spend_copies,ih]
    constructor
    · rintro ⟨⟨h,mid⟩,final⟩
      refine ⟨h,fun i lo hi => ?_⟩
      by_cases e : i = n+1
      · subst i; exact final
      · exact mid i lo (by omega)
    · rintro ⟨h,mid⟩
      exact ⟨⟨h,fun i lo hi => mid i lo (by omega)⟩,mid _ (by omega) le_rfl⟩

/-- Keep a complete final copy in reserve after even the last tested
residue. This excludes a change of the active set in the interior. -/
theorem run_between (k : Keys α) (p : Option α) (r : α → Int) (w s : List α)
    {i j m : Nat} (ij : i ≤ j) (jm : j ≤ m)
    (guard : ∀ x, ((m : Int)+1)*w.count x + s.count x ≤ r x)
    (hi : Run k p (shift r w i) s) (hm : Run k p (shift r w m) s) :
    Run k p (shift r w j) s := by
  induction s generalizing p r with
  | nil => trivial
  | cons a s ih =>
    have stable (d : Nat) (le : d ≤ m) (x : α) :
        0 < shift r w d x ↔ 0 < r x := by
      unfold shift
      have h := guard x
      rw [Int.add_mul,Int.one_mul] at h
      have mul := Int.mul_le_mul_of_nonneg_right
        (show (d : Int) ≤ m by omega) (show (0 : Int) ≤ w.count x by omega)
      by_cases nil : w.count x = 0
      · simp [nil]
      · have := Int.mul_nonneg (show (0 : Int) ≤ d by omega) (show (0 : Int) ≤ w.count x by omega)
        omega
    have act (d : Nat) (le : d ≤ m) (x : α) : Active (shift r w d) x ↔ Active r x := by
      have zero (y : α) : shift r w d y = 0 ↔ r y = 0 := by
        by_cases nil : w.count y = 0
        · simp [shift,nil]
        have h := guard y
        have pos : 0 < r y := by
          rw [Int.add_mul,Int.one_mul] at h
          have := Int.mul_nonneg (show (0 : Int) ≤ m by omega)
            (show (0 : Int) ≤ w.count y by omega)
          omega
        have := (stable d le y).mpr pos
        omega
      simp only [Active,stable d le,zero]
    rw [Run] at hi hm ⊢
    constructor
    · refine ⟨(act j jm a).mpr ((act i (ij.trans jm) a).mp hi.1.1),fun b hb => ?_⟩
      have active := (act j jm b).mp hb
      have first := hi.1.2 b ((act i (ij.trans jm) b).mpr active)
      have final := hm.1.2 b ((act m le_rfl b).mpr active)
      rcases first with lt | ⟨eq,l⟩
      · exact .inl lt
      exact .inr ⟨eq,leads_between k r w a b ij jm l
        ((final.resolve_left (by omega)).2)⟩
    · have comm (d : Nat) : spend (shift r w d) [a] = shift (spend r [a]) w d := by
        funext; simp only [spend,shift]; omega
      rw [comm] at hi hm ⊢
      refine ih (some a) (spend r [a]) ?_ hi.2 hm.2
      intro x
      have h := guard x
      rw [show a :: s = [a] ++ s by rfl,List.count_append,Int.natCast_add] at h
      unfold spend; omega

/-- A constant number of literal base-word checks, even for huge powers. -/
def Test (k : Keys α) (p : Option α) (r : α → Int) (w : List α) : Nat → Prop
  | 0 => True
  | 1 => Run k p r w
  | 2 => Run k p r w ∧ Run k (last p w) (shift r w 1) w
  | n+3 => Run k p r w ∧ Run k (last p w) (shift r w 1) w ∧
      Run k (last p w) (shift r w (n+1)) w ∧ Run k (last p w) (shift r w (n+2)) w

theorem test_iff (k : Keys α) (p : Option α) (r : α → Int) (w : List α) (n : Nat)
    (guard : ∀ x, (n : Int)*w.count x ≤ r x) :
    Test k p r w n ↔ Run k p r (copies w n) := by
  match n with
  | 0 => exact Iff.rfl
  | 1 => exact Iff.rfl
  | 2 =>
    rw [run_copies,Test]
    exact ⟨fun h => ⟨h.1,fun i lo hi => by rw [show i = 1 by omega]; exact h.2⟩,
      fun h => ⟨h.1,h.2 1 le_rfl le_rfl⟩⟩
  | n+3 =>
    rw [run_copies,Test]
    constructor
    · rintro ⟨h,a,b,c⟩
      refine ⟨h,fun i lo hi => ?_⟩
      by_cases eq : i = n+2
      · subst i; exact c
      exact run_between _ _ _ _ _ lo (by omega) (fun x => by
        have h := guard x
        simp only [Int.natCast_add,show ((3 : Nat) : Int) = 1+1+1 by decide,show ((1 : Nat) : Int) = 1 by rfl,Int.add_mul,Int.one_mul] at h ⊢
        omega) a b
    · rintro ⟨h,g⟩
      exact ⟨h,g _ le_rfl (by omega),g _ (by omega) (by omega),g _ (by omega) le_rfl⟩

def Tests (k : Keys α) (p : Option α) (r : α → Int) : Code α → Prop
  | [] => True
  | (_,0) :: c => Tests k p r c
  | (w,n+1) :: c => Test k p r w (n+1) ∧ Tests k (last p w) (shift r w (n+1)) c

theorem tests_iff (k : Keys α) (p : Option α) (r : α → Int) (c : Code α)
    (guard : ∀ x, ((decode c).count x : Int) ≤ r x) :
    Tests k p r c ↔ Run k p r (decode c) := by
  induction c generalizing p r with
  | nil => exact Iff.rfl
  | cons f c ih =>
    obtain ⟨w,n⟩ := f
    cases n with
    | zero => exact ih p r guard
    | succ n =>
      simp only [decode_cons,List.count_append,copies_count] at guard
      have budget (x : α) : ((n+1 : Nat) : Int) * w.count x + (decode c).count x ≤ r x := by
        specialize guard x; rw [Int.natCast_add,Int.natCast_mul] at guard; exact guard
      rw [Tests,decode_cons,run_append,last_copies,spend_copies,test_iff,ih]
      · intro x; specialize budget x; unfold shift; omega
      · intro x; specialize budget x; omega

end CompressedJump.Batch
