import MathProofs.SparseEditRootedTraces.Results

/-! A specification independent of the dart recurrence. Write a word of
length h starting at x, append its first two symbols (cyclically), and
check each consecutive triple. Words are plain lists, with no quotient by
rotation or reversal and no choice of a marked period. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V]

def legal (G : Graph V) : List V → Prop
  | x :: y :: z :: l => edge x y ∈ G ∧ z ≠ x ∧ edge y z ∈ G ∧ legal G (y :: z :: l)
  | _ => True

def Word (G : Graph V) (x : V) (h : ℕ) (w : List V) : Prop :=
  w.length = h ∧ ∃ y l, w ++ [x,y] = x :: y :: l ∧ legal G (x :: y :: l)

variable [Fintype V]

def spell (G : Graph V) (f : Dart V) : ℕ → Dart V → Finset (List V)
  | 0, e => if e = f then {[]} else ∅
  | i+1, e => ((steps G e).biUnion (spell G f i)).image (List.cons e.1)

theorem spell_iff (G : Graph V) (f : Dart V) (i : ℕ) (e : Dart V) (w : List V) :
    w ∈ spell G f i e ↔ w.length = i ∧
      ∃ l, w ++ [f.1,f.2] = e.1 :: e.2 :: l ∧ legal G (e.1 :: e.2 :: l) := by
  induction i generalizing w e with
  | zero =>
    obtain ⟨u,v⟩ := f
    obtain ⟨x,y⟩ := e
    cases w <;> simp [spell, eq_comm, legal] <;> grind
  | succ i ih =>
    rw [spell,mem_image]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨q,hq,hw⟩ := mem_biUnion.mp hw
      obtain ⟨ha,hs,hn,hb⟩ := step_iff.mp hq
      obtain ⟨hl,l,he,hc⟩ := (ih q w).mp hw
      refine ⟨by simp [hl],q.2 :: l,?_,?_⟩
      · rw [List.cons_append, he, hs]
      · rw [legal]
        exact ⟨ha,hn,hs.symm ▸ hb,hs.symm ▸ hc⟩
    · rintro ⟨hl,l,he,hc⟩
      obtain ⟨a,w,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
      rw [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      cases l with
      | nil => have h := congrArg List.length he; simp at h
      | cons z l =>
        rw [legal] at hc
        refine ⟨w,mem_biUnion.mpr ⟨(e.2,z),step_iff.mpr ⟨hc.1,rfl,hc.2.1,hc.2.2.1⟩,
          (ih _ _).mpr ⟨by simpa using hl,l,he,hc.2.2.2⟩⟩,rfl⟩

theorem spell_card (G : Graph V) (f : Dart V) (i : ℕ) (e : Dart V) :
    ((spell G f i e).card : ℤ) = walks G i e f := by
  induction i generalizing e with
  | zero => by_cases h : e = f <;> simp [spell,walks,h]
  | succ i ih =>
    rw [spell, card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), card_biUnion]
    · simp only [Nat.cast_sum, ih, walks]
    · intro p _ q _ hn
      refine disjoint_left.mpr fun w hp hq => hn ?_
      obtain ⟨_,l,hl,_⟩ := (spell_iff ..).mp hp
      obtain ⟨_,l',hl',_⟩ := (spell_iff ..).mp hq
      have h := List.cons.inj (hl.symm.trans hl')
      exact Prod.ext h.1 (List.cons.inj h.2).1

def vertexWords (G : Graph V) (x : V) (t : ℕ) :=
  (adj G x).biUnion fun y => spell G (x,y) (t+1) (x,y)

theorem vertexWords_iff (G : Graph V) (x : V) (t : ℕ) (w : List V) :
    w ∈ vertexWords G x t ↔ Word G x (t+1) w := by
  rw [vertexWords,mem_biUnion,Word]
  constructor
  · rintro ⟨y,_,h⟩
    obtain ⟨hl,he⟩ := (spell_iff ..).mp h
    exact ⟨hl,y,he⟩
  · rintro ⟨hl,y,l,he,hc⟩
    refine ⟨y,mem_adj.mpr ?_,(spell_iff ..).mpr ⟨hl,l,he,hc⟩⟩
    cases l with
    | nil => have h := congrArg List.length he; simp [hl] at h
    | cons z l => rw [legal] at hc; exact hc.1

theorem word_count (G : Graph V) (x : V) (t : ℕ) :
    ((vertexWords G x t).card : ℤ) = rooted G x t := by
  rw [vertexWords,card_biUnion]
  · simp only [Nat.cast_sum,spell_card,rooted]
  · intro y _ z _ hn
    refine disjoint_left.mpr fun w hy hz => hn ?_
    obtain ⟨hl,l,he,_⟩ := (spell_iff ..).mp hy
    obtain ⟨_,l',he',_⟩ := (spell_iff ..).mp hz
    cases w with
    | nil => simp at hl
    | cons a w => cases w <;> simp at he he' <;> grind

theorem Result.output {G : Graph V} {r : V} {H d k M t P L visits : ℕ} {bs : List (Graph V)}
    (h : Result G r H d k M t P L visits bs) (x : V) (j : Fin H) :
    (run G r H bs).1 x j = (vertexWords G x j.val).card := by
  rw [h.exactCounts,word_count]
  rfl

end SparseEdit
