import MathProofs.DyadicRank.MomentKeyLevels

/-! A reusable presence table and a list of occupied keys. Clear
just the marked locations, including the mandatory blank marker. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentShore
open Route (Input)
variable {n : ℕ} {I : Type} [DecidableEq I]

structure Bucket (n : ℕ) where
  marked : Key n → Bool
  items : List (Key n)

def add (a : Key n) (b : Bucket n) : Bucket n :=
  if b.marked a then b else
    ⟨Function.update b.marked a true,a :: b.items⟩

def scan (D : Book n) : List (Fin n) → Bucket n
  | [] => ⟨fun a => decide (a = none),[none]⟩
  | x::xs => add (D.key x) (scan D xs)

def clear (b : Key n → Bool) : List (Key n) → Key n → Bool
  | [] => b
  | a::as => Function.update (clear b as) a false

theorem clear_read (b : Key n → Bool) (as : List (Key n)) (a : Key n) :
    clear b as a = true ↔ b a = true ∧ a ∉ as := by
  induction as with
  | nil => simp [clear]
  | cons x xs ih =>
    by_cases h : a = x
    · subst x
      simp [clear]
    · simp [clear,Function.update_of_ne h,ih,h]

theorem scan_spec (D : Book n) (vs : List (Fin n)) :
    let b := scan D vs
    b.items.Nodup ∧ (∀ a, b.marked a = true ↔ a ∈ b.items) ∧
      b.items.toFinset = insert none (vs.toFinset.image D.key) := by
  induction vs with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨hn,hm,he⟩ := ih
    rw [scan,add]
    split
    next h =>
      have hx : D.key x ∈ (scan D xs).items.toFinset :=
        List.mem_toFinset.mpr ((hm _).mp h)
      rw [he] at hx
      refine ⟨hn,hm,?_⟩
      rw [he,List.toFinset_cons,image_insert]
      ext a
      rw [mem_insert] at hx
      simp only [mem_insert]
      by_cases ha : a = D.key x
      · subst a
        exact iff_of_true hx (Or.inr (Or.inl rfl))
      · simp [ha]
    next h =>
      refine ⟨List.nodup_cons.mpr ⟨mt (hm _).mpr h,hn⟩,?_,?_⟩
      · intro a
        by_cases ha : a = D.key x
        · subst a
          simp
        · simp [Function.update_of_ne ha,hm,ha]
      · ext a
        simp only [List.toFinset_cons,he,image_insert,mem_insert]
        exact or_left_comm

theorem scan_reset (D : Book n) (vs : List (Fin n)) :
    let b := scan D vs
    clear b.marked b.items = fun _ => false := by
  obtain ⟨_,hm,_⟩ := scan_spec D vs
  funext a
  change clear (scan D vs).marked (scan D vs).items a = false
  cases he : clear (scan D vs).marked (scan D vs).items a with
  | false => rfl
  | true =>
    have hx := (clear_read _ _ _).mp he
    exact (hx.2 ((hm a).mp hx.1)).elim

theorem scan_length (D : Book n) (vs : List (Fin n)) :
    (scan D vs).items.length ≤ vs.length+1 := by
  obtain ⟨hn,_,he⟩ := scan_spec D vs
  rw [← List.toFinset_card_of_nodup hn,he]
  exact (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans vs.toFinset_card_le))

def palette (S : Finset (Key n)) (B C : Finset I) :=
  if B = ∅ ∨ C = ∅ then {none} else S

variable {N : Input n} {D : Book n} {s t : Finset (Fin n)}

theorem Local.image (h : Local N D s t) :
    (s.image D.key).image D.read = s.image fun x => (N x).toFinset ∩ t := by
  rw [image_image]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,hx,(h x hx).symm.trans he⟩
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,hx,(h x hx).trans he⟩

theorem palette_spec (hl : Local N D s t) (hr : Local N D t s)
    {vs : List (Fin n)} (hv : s ∪ t = vs.toFinset) (B C : Finset I) :
    let S := palette (scan D vs).items.toFinset B C
    none ∈ S ∧ (∀ a ∈ S, D.Valid a) ∧ S.image D.read = colors N s t B C := by
  simp only [(scan_spec D vs).2.2,← hv,palette,colors]
  split
  · simp [Book.Valid,Book.blank]
  · refine ⟨mem_insert_self _ _,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with h|h
      · exact Or.inl h
      · obtain ⟨x,_,hx⟩ := mem_image.mp h
        exact Or.inr ⟨x,hx⟩
    · rw [image_insert,Book.blank,image_union,image_union,hl.image,hr.image]

end DyadicRank.MomentKey
