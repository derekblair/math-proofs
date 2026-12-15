import MathProofs.Erdos151.RamseyLong

/-! A partial assignment of the six marks. Each row is represented by
two masks, for required and excluded vertices. Two further masks bound
the number of marks that a vertex can still receive. -/
open Finset
namespace Erdos151

def bitAt (x : Fin 34) : ℕ := 2 ^ x.val

def InMask (x : Fin 34) (u : ℕ) := u.testBit x.val = true

theorem mask_or {x : Fin 34} {u v : ℕ} : InMask x (u ||| v) ↔ InMask x u ∨ InMask x v := by
  simp [InMask]

theorem mask_here {x y : Fin 34} : InMask y (bitAt x) ↔ x = y := by
  simp [InMask,bitAt,Nat.testBit_two_pow,Fin.ext_iff]

def maskEdge (M : Fin 34 → ℕ) (x y : Fin 34) : Bool := (M x).testBit y.val

structure Slots where
  yes : Fin 6 → ℕ
  no : Fin 6 → ℕ
  one : ℕ
  full : ℕ

def Slots.start (high : ℕ) : Slots := ⟨fun _ => 0,fun _ => 0,high,0⟩

def Slots.write (f : Fin 6 → ℕ) (a : Fin 6) (v : ℕ) (b : Fin 6) :=
  if a = b then f b ||| v else f b

def Slots.take (S : Slots) (M : Fin 34 → ℕ) (a : Fin 6) (x : Fin 34) : Slots :=
  ⟨write S.yes a (bitAt x),write S.no a (M x),S.one ||| bitAt x,
    if (S.one.testBit x.val && !(S.yes a).testBit x.val) then S.full ||| bitAt x else S.full⟩

def Slots.skip (S : Slots) (a : Fin 6) (x : Fin 34) : Slots :=
  { S with no := write S.no a (bitAt x) }

def Slots.Seen (S : Slots) (p : Fin 6 ≃ Fin 6) (x : Fin 34) (z : Fin 6) : Prop :=
  ∃ i, p i = z ∧ InMask x (S.yes i)

structure Slots.Valid (S : Slots) (L : Fin 34 → Finset (Fin 6)) (p : Fin 6 ≃ Fin 6) : Prop where
  pos : ∀ a x, InMask x (S.yes a) → p a ∈ L x
  neg : ∀ a x, InMask x (S.no a) → p a ∉ L x
  room : ∀ x, InMask x S.one → ∀ a ∈ L x, ∀ b ∈ L x, a ≠ b → S.Seen p x a ∨ S.Seen p x b
  used : ∀ x, InMask x S.full → ∀ a ∈ L x, S.Seen p x a

variable {M : Fin 34 → ℕ} {S : Slots} {L : Fin 34 → Finset (Fin 6)} {p : Fin 6 ≃ Fin 6}

theorem Slots.written {f : Fin 6 → ℕ} {a b : Fin 6} {v : ℕ} {x : Fin 34} :
    InMask x (write f a v b) ↔ InMask x (f b) ∨ (a = b ∧ InMask x v) := by
  by_cases e : a = b <;> simp [write,e,mask_or]

theorem Slots.Valid.skip (s : S.Valid L p) {a : Fin 6} {x : Fin 34} (h : p a ∉ L x) :
    (S.skip a x).Valid L p := by
  refine ⟨s.pos,?_,s.room,s.used⟩
  intro b y t
  rcases written.mp t with t|⟨rfl,u⟩
  · exact s.neg b y t
  · rw [← mask_here.mp u]
    exact h

theorem Slots.Valid.take (s : S.Valid L p) (r : LabelRules (maskEdge M) L false)
    (two : ∀ x, (L x).card ≤ 2) {a : Fin 6} {x : Fin 34} (h : p a ∈ L x) :
    (S.take M a x).Valid L p := by
  have keep (y z) (t : S.Seen p y z) : (S.take M a x).Seen p y z := by
    obtain ⟨i,e,m⟩ := t
    exact ⟨i,e,written.mpr (.inl m)⟩
  have new : (S.take M a x).Seen p x (p a) :=
    ⟨a,rfl,written.mpr (.inr ⟨rfl,mask_here.mpr rfl⟩)⟩
  constructor
  · intro b y t
    rcases written.mp t with t|⟨rfl,u⟩
    · exact s.pos b y t
    · rw [← mask_here.mp u]
      exact h
  · intro b y t
    rcases written.mp t with t|⟨rfl,u⟩
    · exact s.neg b y t
    · exact disjoint_left.mp (r.apart x y u) h
  · intro y u i mi j mj ne
    rcases mask_or.mp u with t|t
    · exact (s.room y t i mi j mj ne).imp (keep y _) (keep y _)
    have eq := mask_here.mp t
    subst y
    by_cases e : p a = i
    · exact .inl (e ▸ new)
    by_cases f : p a = j
    · exact .inr (f ▸ new)
    have sub : ({p a,i,j} : Finset (Fin 6)) ⊆ L x :=
      insert_subset h (insert_subset mi (singleton_subset_iff.mpr mj))
    have bad := (card_le_card sub).trans (two x)
    rw [card_insert_of_notMem (by simp [e,f]),card_pair_eq_two_iff.mpr ne] at bad
    omega
  · intro y t i m
    simp only [Slots.take] at t
    split at t
    · rename_i cond
      rcases mask_or.mp t with t|t
      · exact keep y i (s.used y t i m)
      have eq := mask_here.mp t
      subst y
      by_cases e : p a = i
      · exact e ▸ new
      obtain ⟨one,no⟩ := Bool.and_eq_true_iff.mp cond
      apply keep
      refine (s.room x one _ h _ m e).resolve_left ?_
      rintro ⟨j,eq,t⟩
      have := p.injective eq
      subst j
      simp [InMask] at t
      simp [t] at no
    · exact keep y i (s.used y t i m)

def Slots.blocked (S : Slots) (a : Fin 6) (x : Fin 34) : Bool :=
  (S.no a).testBit x.val || (S.full.testBit x.val && !(S.yes a).testBit x.val)

theorem Slots.Valid.available (s : S.Valid L p) {a : Fin 6} {x : Fin 34} (h : p a ∈ L x) :
    S.blocked a x = false := by
  have neg := Bool.eq_false_iff.mpr (fun t => s.neg a x t h)
  unfold Slots.blocked
  by_cases t : InMask x S.full
  · obtain ⟨i,e,m⟩ := s.used x t _ h
    have := p.injective e
    subst i
    simp [neg,show (S.yes a).testBit x.val = true from m]
  · simp [neg,Bool.eq_false_iff.mpr t]

/-- Unused rows may be renamed, so only one fresh name has to be tried. -/
def Slots.freeFrom (S : Slots) (k : Fin 6) :=
  decide (∀ i, k ≤ i → S.yes i = 0 ∧ S.no i = 0)

theorem Slots.Valid.rename (s : S.Valid L p) {k : Fin 6}
    (free : S.freeFrom k = true ∨ k = 5) (z : Fin 6) :
    ∃ q : Fin 6 ≃ Fin 6, S.Valid L q ∧ ∃ i ≤ k, q i = z := by
  obtain ⟨j,rfl⟩ := p.surjective z
  by_cases le : j ≤ k
  · exact ⟨p,s,j,le,rfl⟩
  have lt := lt_of_not_ge le
  have empty := of_decide_eq_true (free.resolve_right (by omega))
  let q := (Equiv.swap k j).trans p
  have fix (i : Fin 6) (t : S.yes i ≠ 0 ∨ S.no i ≠ 0) : q i = p i := by
    have low : i < k := lt_of_not_ge fun b =>
      t.elim (fun h => h (empty i b).1) (fun h => h (empty i b).2)
    exact congrArg p (Equiv.swap_apply_of_ne_of_ne low.ne (low.trans lt).ne)
  have nz {u : ℕ} {x : Fin 34} (h : InMask x u) : u ≠ 0 := by
    rintro rfl
    simp [InMask] at h
  have keep (x a) (h : S.Seen p x a) : S.Seen q x a := by
    obtain ⟨i,t,m⟩ := h
    exact ⟨i,(fix i (.inl (nz m))).trans t,m⟩
  refine ⟨q,⟨?_,?_,?_,?_⟩,k,le_rfl,congrArg p (Equiv.swap_apply_left k j)⟩
  · intro i x t
    rw [fix i (.inl (nz t))]
    exact s.pos i x t
  · intro i x t
    rw [fix i (.inr (nz t))]
    exact s.neg i x t
  · intro x t a u b v e
    exact (s.room x t a u b v e).imp (keep x _) (keep x _)
  · exact fun x t a u => keep x a (s.used x t a u)

end Erdos151
