import MathProofs.PrototypeMotifs.Peel
import MathProofs.PrototypeMotifs.Gates

namespace PrototypeMotifs
open Finset
variable {V : Type} [LinearOrder V]

/-- A slot is the position in a field list sorted by vertex label. -/
def slot (s : Finset V) (x : V) := (s.filter (· < x)).card

theorem slot_lt {s : Finset V} {x : V} (h : x ∈ s) : slot s x < s.card :=
  card_lt_card ⟨filter_subset _ _,fun e => (lt_irrefl x) (mem_filter.mp (e h)).2⟩

theorem slot_mono {s : Finset V} {x y : V} (h : x ∈ s) (e : x < y) : slot s x < slot s y :=
  card_lt_card ⟨fun _ p => mem_filter.mpr ⟨(mem_filter.mp p).1,(mem_filter.mp p).2.trans e⟩,
    fun u => (lt_irrefl x) (mem_filter.mp (u (mem_filter.mpr ⟨h,e⟩))).2⟩

def readAt (s : Finset V) (a : V) (i : ℕ) : V :=
  let T := s.filter fun x => slot s x = i
  if h : T.Nonempty then T.min' h else a

theorem readAt_mem (s : Finset V) (a : V) (i : ℕ) :
    readAt s a i = a ∨ readAt s a i ∈ s ∧ slot s (readAt s a i) = i := by
  unfold readAt
  dsimp only
  split
  · exact .inr (mem_filter.mp (min'_mem _ _))
  · exact .inl rfl

theorem readAt_slot {s : Finset V} {x : V} (h : x ∈ s) (a : V) :
    readAt s a (slot s x) = x := by
  unfold readAt
  dsimp only
  split
  next n =>
    obtain ⟨q,r⟩ := mem_filter.mp (min'_mem _ n)
    exact le_antisymm (le_of_not_gt fun e => (slot_mono h e).ne r.symm)
      (le_of_not_gt fun e => (slot_mono q e).ne r)
  next n => exact (n ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩).elim

variable [Fintype V] {A : Fields V} {n w : ℕ}

noncomputable section
open scoped Classical
def ready (A : Fields V) (w : ℕ) : Prop :=
  (∀ v, v ∈ A v) ∧ Fan (later A w) (4*w)

theorem keeps (r : ready A w) (x : V) : x ∈ later A w x :=
  mem_filter.mpr ⟨mem_univ _,⟨x,r.1 x,r.1 x⟩,le_rfl⟩

def grow (A : Fields V) (w : ℕ) := compose A (later A w)

theorem reads_grow (r : ready A w) {f : V → V} (h : Reads A f) :
    Reads (grow A w) f := fun x => mem_biUnion.mpr ⟨f x,h x,keeps r _⟩

theorem grow_width (r : ready A w) (h : Width A w) :
    Width (grow A w) (w*(4*w)) :=
  h.compose r.2 (keeps r) (fun _ _ p => (mem_filter.mp p).2.1)

abbrev Code (m w : ℕ) := Fin m × (Fin m → Fin (4*w+1))

def before (A : Fields V) (w : ℕ) {m : ℕ} (a : Fin m → V) :=
  univ.filter fun i => ∀ j, rank A w (a i) ≤ rank A w (a j)

def lead (A : Fields V) (w : ℕ) {m : ℕ} (a : Fin m → V) (h : 0 < m) : Fin m :=
  (before A w a).min' (by
    obtain ⟨i,p,q⟩ := exists_min_image univ (fun i => rank A w (a i))
      ⟨⟨0,h⟩,mem_univ _⟩
    exact ⟨i,mem_filter.mpr ⟨p,fun j => q j (mem_univ j)⟩⟩)

def key (s : List (Tie V n)) (x : V) (i : Fin s.length) := (s.get i).src x

def code (A : Fields V) (w : ℕ) (s : List (Tie V n)) (h : 0 < s.length) (x : V) :
    Code s.length w :=
  let a := key s x
  let i := lead A w a h
  (i,fun j => Fin.ofNat _ (slot (later A w (a i)) (a j)))

def decode (A : Fields V) (w : ℕ) (z : V) (i : Fin (4*w+1)) :=
  readAt (later A w z) z i.val

theorem decode_mem (r : ready A w) (z : V) (i : Fin (4*w+1)) :
    decode A w z i ∈ later A w z := by
  rcases readAt_mem (later A w z) z i.val with p|p
  · unfold decode; rw [p]; exact keeps r z
  · exact p.1

def Tied (A : Fields V) (s : List (Tie V n)) :=
  ∀ t ∈ s, Reads A t.src ∧ Reads A t.dst

theorem recover_key (r : ready A w) {s : List (Tie V n)} (p : Tied A s)
    (h : 0 < s.length) (x : V) (j : Fin s.length) :
    decode A w (key s x (code A w s h x).1) ((code A w s h x).2 j) = key s x j := by
  let a := key s x
  let i := lead A w a h
  have u : i ∈ before A w a := min'_mem _ _
  have v (l : Fin s.length) : a l ∈ A x := (p _ (List.get_mem _ l)).1 _
  have e : a j ∈ later A w (a i) :=
    mem_filter.mpr ⟨mem_univ _,⟨x,v i,v j⟩,(mem_filter.mp u).2 j⟩
  have b := (slot_lt e).trans_le (r.2 _)
  change readAt (later A w (a i)) (a i) (slot (later A w (a i)) (a j) % (4*w+1)) = a j
  rw [Nat.mod_eq_of_lt (by omega),readAt_slot e]

end
end PrototypeMotifs
