import MathProofs.TomarPencil.Partitions
import MathProofs.TomarPencil.Classification

/-! Compute the common pair masks. It suffices to prove inclusion of the
generated mask sets in the four lists of a catalog entry. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

namespace Board
variable {B : Board P L} (key : ℕ → L × L)

def marked (R : Finset (Object P L)) (k : ℕ) : Prop :=
  (key k).1 ≠ (key k).2 ∧ ∃ p ∈ univ, ∃ q ∈ univ, Sum.inl (p,(key k).1) ∈ R ∧ Sum.inl (q,(key k).2) ∈ R

instance (R : Finset (Object P L)) (k : ℕ) : Decidable (marked key R k) :=
  inferInstanceAs (Decidable ((key k).1 ≠ (key k).2 ∧ ∃ p ∈ (univ : Finset (Fin 3)),
    ∃ q ∈ (univ : Finset (Fin 3)), Sum.inl (p,(key k).1) ∈ R ∧ Sum.inl (q,(key k).2) ∈ R))

def mask (R : Finset (Object P L)) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if marked key R n then 2^n else 0) ||| mask R n

theorem bit {R : Finset (Object P L)} {k n : ℕ} (h : (mask key R n).testBit k = true) :
    marked key R k := by
  induction n with
  | zero => simp [mask] at h
  | succ n ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i t
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact h ▸ t
      simp at h
    exact ih h

variable (next : ExactCover.Pivot (Object P L))

def masks (B : Board P L) (i : Fin 4) :=
  ExactCover.solve (B.poolRows i) (fun R => mask key R 243) next 9 (B.objects i)

theorem Cover.hit {i : Fin 4} (C : B.Cover i) :
    ∃ m ∈ B.masks key next i, ∀ k, m.testBit k = true → C.containsPair (key k) := by
  refine ExactCover.exhaustive _ _ _ C.bundle _ (le_of_eq C.size) ?_ C.partition
  intro x hx
  refine ⟨C.bundle_in hx,fun _ h => (C.mem_bundle.mp h).1,?_⟩
  intro k hk
  obtain ⟨n,p,_,q,_,a,b⟩ := bit key hk
  exact ⟨n,x,hx,p,q,(C.mem_bundle.mp a).2,(C.mem_bundle.mp b).2⟩

/-- The discrete test remaining after choosing coordinates. The pivot may
depend on the available rows of each direction. -/
def Listed (B : Board P L) (choose : Fin 4 → ExactCover.Pivot (Object P L)) :
    List (List ℕ) → List (Fin 4) → Prop
  | [], [] => True
  | r :: rs, i :: is =>
    i ∉ is ∧ (∀ m ∈ B.masks key (choose i) i, m ∈ r) ∧ Listed B choose rs is
  | _, _ => False

theorem encodes_of_listed {choose : Fin 4 → ExactCover.Pivot (Object P L)}
    {rs : List (List ℕ)} {dirs : List (Fin 4)} (h : B.Listed key choose rs dirs) :
    B.Encodes key rs dirs := by
  induction rs generalizing dirs with
  | nil =>
    cases dirs
    · exact .nil
    · contradiction
  | cons r rs ih =>
    cases dirs with
    | nil => contradiction
    | cons i is =>
      rw [Listed] at h
      refine .cons h.1 ?_ (ih h.2.2)
      intro C
      obtain ⟨m,hm,t⟩ := C.hit key (choose i)
      exact ⟨m,h.2.1 m hm,t⟩

end Board

/-- Only boards matching one of the kernel-enumerated patterns need be
processed. This statement does not quantify over arbitrary covers. -/
def Census (P L : Type*) [DecidableEq P] [DecidableEq L] (tables : List Entry) : Prop :=
  ∀ t ∈ Patterns.candidates, ∀ B : Board P L, B.Sieved → B.Matches t →
    ∃ e ∈ tables, ∃ key choose dirs, B.Listed key choose e.choices dirs

theorem enumerated_of_census {tables : List Entry} (h : Census P L tables) :
    Enumerated P L tables := by
  apply enumerated_of_cases
  intro t ht B hb hm
  obtain ⟨e,he,key,choose,dirs,v⟩ := h t ht B hb hm
  exact ⟨e,he,key,dirs,Board.encodes_of_listed key v⟩

end TomarPencil
