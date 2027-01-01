import MathProofs.Erdos151.RamseyRowMasks

/-! Each output of the row search gets a bit in a common list.
Bit i of a signature says that output i is a disjoint six-set.
A repeated row is safe exactly when its signature is nonzero.
Test the second condition by searching suffixes for disjoint signatures. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks

def signatureAt (k a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => (signatureAt k a ts <<< 1) |||
      (if t.2 = k ∧ t.1 &&& a = 0 then 1 else 0)

abbrev signature := signatureAt 6

def everyTail (p : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => p x xs && everyTail p xs

def excludes : ℕ → List ℕ → Bool
  | 0, _ => false
  | k+1, xs => everyTail (fun x ys => excludes k (ys.filter fun y => x &&& y == 0)) xs

def signatures (g : List ℕ) :=
  let ts := rows g
  ts.map fun t => signature t.1 ts

def check (g : List ℕ) : Bool :=
  let xs := signatures g
  (xs.all fun x => x != 0) && excludes 6 xs

theorem common_bit_at {k a b i : ℕ} {ts : List (ℕ × ℕ)}
    (u : (signatureAt k a ts).testBit i = true) (v : (signatureAt k b ts).testBit i = true) :
    ∃ t ∈ ts, t.2 = k ∧ t.1 &&& a = 0 ∧ t.1 &&& b = 0 := by
  induction ts generalizing i with
  | nil => simp [signatureAt] at u
  | cons t ts ih =>
    have one (j : ℕ) : (1 : ℕ).testBit j = decide (0 = j) := Nat.testBit_two_pow (n := 0) (m := j)
    cases i with
    | zero =>
      refine ⟨t,List.mem_cons_self ..,?_⟩
      have head (x : ℕ) (w : (signatureAt k x (t :: ts)).testBit 0 = true) :
          t.2 = k ∧ t.1 &&& x = 0 := by
        by_contra no
        rw [signatureAt,ite_eq_right no,Nat.testBit_or,Nat.testBit_shiftLeft] at w
        simp at w
      exact ⟨(head a u).1,(head a u).2,(head b v).2⟩
    | succ i =>
      have tail (x : ℕ) (w : (signatureAt k x (t :: ts)).testBit (i+1) = true) :
          (signatureAt k x ts).testBit i = true := by
        by_cases hit : t.2 = k ∧ t.1 &&& x = 0
        · rw [signatureAt,ite_eq_left hit,Nat.testBit_or,Nat.testBit_shiftLeft,one] at w
          simpa using w
        rw [signatureAt,ite_eq_right hit,Nat.testBit_or,Nat.testBit_shiftLeft] at w
        simpa using w
      obtain ⟨z,m,p⟩ := ih (tail a u) (tail b v)
      exact ⟨z,List.mem_cons_of_mem _ m,p⟩

theorem common_bit {a b i : ℕ} {ts : List (ℕ × ℕ)}
    (u : (signature a ts).testBit i = true) (v : (signature b ts).testBit i = true) :
    ∃ t ∈ ts, t.2 = 6 ∧ t.1 &&& a = 0 ∧ t.1 &&& b = 0 :=
  common_bit_at (k := 6) u v

/-- Find the first member of a nonempty set in the scan. -/
theorem peel {p : ℕ → List ℕ → Bool} {xs : List ℕ} {D : Finset ℕ}
    (ok : everyTail p xs = true) (live : D.Nonempty) (sub : ∀ x ∈ D, x ∈ xs) :
    ∃ x ∈ D, ∃ ys, p x ys = true ∧ ∀ y ∈ D.erase x, y ∈ ys := by
  induction xs with
  | nil =>
    obtain ⟨x,m⟩ := live
    exact (List.not_mem_nil (sub x m)).elim
  | cons x xs ih =>
    rw [everyTail,Bool.and_eq_true] at ok
    obtain ⟨head,rest⟩ := ok
    by_cases m : x ∈ D
    · refine ⟨x,m,xs,head,?_⟩
      intro y u
      obtain ⟨ne,n⟩ := mem_erase.mp u
      exact (List.mem_cons.mp (sub y n)).resolve_left ne
    exact ih rest fun y n =>
      (List.mem_cons.mp (sub y n)).resolve_left (by rintro rfl; exact m n)

theorem excludes_sound {k : ℕ} {xs : List ℕ} {D : Finset ℕ}
    (ok : excludes k xs = true) (size : D.card = k) (sub : ∀ x ∈ D, x ∈ xs)
    (apart : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x &&& y = 0) : False := by
  induction k generalizing D xs with
  | zero => simp [excludes] at ok
  | succ k ih =>
    rw [excludes] at ok
    obtain ⟨x,m,ys,good,more⟩ := peel ok (D := D) (card_pos.mp (by omega)) sub
    apply ih (D := D.erase x) good ((card_erase_of_mem m).trans (by omega))
    · intro y u
      obtain ⟨ne,n⟩ := mem_erase.mp u
      exact List.mem_filter.mpr ⟨more y u,by simp [apart x m y n ne.symm]⟩
    exact fun y u z v => apart y (mem_erase.mp u).2 z (mem_erase.mp v).2

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {Q I J K : Finset V} {f : ℕ → V}
  {g : List ℕ} {a b : ℕ}

theorem Layout.disjoint (r : Layout G Q g f) (s : I ⊆ Q)
    (u : Codes f g.length a I) (v : Codes f g.length b J) (eq : a &&& b = 0) :
    Disjoint I J := by
  apply disjoint_left.mpr
  intro x m n
  obtain ⟨i,t,rfl⟩ := r.onto x (s m)
  have bit : (a &&& b).testBit i = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(u i t).mpr m,(v i t).mpr n⟩
  simp [eq] at bit

theorem Layout.common (r : Layout G Q g f) (u : Codes f g.length a J)
    (v : Codes f g.length b K) (meet : signature a (rows g) &&& signature b (rows g) ≠ 0) :
    MissesSix G Q (J ∪ K) := by
  obtain ⟨i,p⟩ := Nat.exists_testBit_of_ne_zero meet
  rw [Nat.testBit_and,Bool.and_eq_true] at p
  obtain ⟨t,m,s,x,y⟩ := common_bit p.1 p.2
  obtain ⟨T,sub,ind,sz,c⟩ := r.sound m
  exact ⟨T,sub,sz.trans s,ind,disjoint_union_right.mpr
    ⟨r.disjoint sub c u x,r.disjoint sub c v y⟩⟩

theorem Layout.tests (r : Layout G Q g f) (ok : check g = true) : MaxRowTests G Q := by
  change ((signatures g).all (fun x => x != 0) && excludes 6 (signatures g)) = true at ok
  obtain ⟨nonzero,safe⟩ := Bool.and_eq_true_iff.mp ok
  have nz (z) (m : z ∈ rows g) : signature z.1 (rows g) ≠ 0 := by
    have i : signature z.1 (rows g) ∈ signatures g := List.mem_map.mpr ⟨z,m,rfl⟩
    simpa using List.all_eq_true.mp nonzero _ i
  constructor
  · intro J mx
    obtain ⟨z,m,c⟩ := r.complete mx
    have p := r.common c c (by rw [Nat.and_self]; exact nz z m)
    rwa [union_idempotent] at p
  intro D size maximal
  have one (J) (m : J ∈ D) := r.complete (maximal J m)
  choose! z mem code using one
  let w := fun J => signature (z J).1 (rows g)
  by_contra fail
  have apart (J) (i : J ∈ D) (K) (j : K ∈ D) (ne : J ≠ K) : w J &&& w K = 0 := by
    by_contra meet
    exact fail ⟨J,i,K,j,ne,r.common (code J i) (code K j) meet⟩
  have inj : Set.InjOn w ↑D := by
    intro J i K j eq
    by_contra ne
    have h := apart J i K j ne
    rw [eq,Nat.and_self] at h
    exact nz _ (mem K j) h
  apply excludes_sound (D := D.image w) safe ((card_image_of_injOn inj).trans size)
  · intro x i
    obtain ⟨J,m,rfl⟩ := mem_image.mp i
    exact List.mem_map.mpr ⟨z J,mem J m,rfl⟩
  intro x i y j ne
  obtain ⟨J,m,rfl⟩ := mem_image.mp i
  obtain ⟨K,n,rfl⟩ := mem_image.mp j
  exact apart J m K n (fun eq => ne (congrArg w eq))

/-- The only remaining catalogue obligation is coverage up to numbering.
The test checks no graph that is absent from the catalogue. -/
def Covers (V : Type*) (graphs : List (List ℕ)) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2 * e → ∃ g ∈ graphs, ∃ f, Layout G Q g f

theorem Covers.windows {graphs : List (List ℕ)} (c : Covers V graphs)
    (ok : ∀ g ∈ graphs, check g = true) : WindowTests V := by
  intro A T e h w m
  obtain ⟨g,i,f,r⟩ := c h w m
  exact r.tests (ok g i)

end
end Erdos151.ActiveCuts.RowMasks
