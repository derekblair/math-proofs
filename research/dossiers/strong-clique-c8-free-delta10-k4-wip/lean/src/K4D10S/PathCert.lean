module

/-
K4D10S.PathCert — certificate trees for "few non-edges ⇒ a good walk exists" with a SOUNDNESS PROOF (core Lean, no
Mathlib; native, Neon review pending). Reusable for Lemma Q's path facts (D ⊇ K5 − 2 edges), K7C's Hamilton-connectedness
(K7 − M, |M| ≤ 3) and gen43 leaf checks.
Graph: any symmetric `g : Nat → Nat → Bool`. `nonedges n g` = number of pairs a < b < n with g a b = false.
Goal: a concrete Bool predicate `ok : List Nat → Bool` on vertex lists (endpoints, length, distinctness, …).
Tree: `wit w` (w satisfies ok and every consecutive pair is a known edge), `cnt` (more than k known non-edges, all
distinct pairs a < b < n: contradiction), `split a b l r` (l: ab is an edge, r: ab is a non-edge).
Theorem `pchk_sound`: `pchk n k ok [] [] t = true`, g symmetric, nonedges n g ≤ k ⇒ ∃ w, ok w ∧ walk g w.
-/

@[expose] public section

namespace K4D10S.PC

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => ((List.range n).filter (fun b => a < b)).map (fun b => (a, b)))

def nonedges (n : Nat) (g : Nat → Nat → Bool) : Nat := ((allPairs n).filter (fun p => !g p.1 p.2)).length

def key (x y : Nat) : Nat × Nat := (min x y, max x y)

/-- every consecutive pair of w is a known edge -/
def pathA (A : List (Nat × Nat)) : List Nat → Bool
  | x :: y :: t => A.contains (key x y) && pathA A (y :: t)
  | _ => true

/-- every consecutive pair of w is an edge of g -/
def walk (g : Nat → Nat → Bool) : List Nat → Prop
  | x :: y :: t => g x y = true ∧ walk g (y :: t)
  | _ => True

def nodupP : List (Nat × Nat) → Bool
  | [] => true
  | x :: t => !t.contains x && nodupP t

inductive PT
  | wit (w : List Nat)
  | cnt
  | split (a b : Nat) (l r : PT)

def pchk (n k : Nat) (ok : List Nat → Bool) : List (Nat × Nat) → List (Nat × Nat) → PT → Bool
  | A, _, .wit w => ok w && pathA A w
  | _, F, .cnt => nodupP F && F.all (fun p => (allPairs n).contains p) && decide (k < F.length)
  | A, F, .split a b l r => pchk n k ok ((a, b) :: A) F l && pchk n k ok A ((a, b) :: F) r

def Inv (g : Nat → Nat → Bool) (A F : List (Nat × Nat)) : Prop :=
  (∀ p ∈ A, g p.1 p.2 = true) ∧ (∀ p ∈ F, g p.1 p.2 = false)

theorem g_key (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (x y : Nat) :
    g (key x y).1 (key x y).2 = g x y := by
  unfold key
  rcases Nat.le_total x y with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h, hsym]

theorem walk_of_pathA (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (A : List (Nat × Nat))
    (hA : ∀ p ∈ A, g p.1 p.2 = true) : ∀ w, pathA A w = true → walk g w
  | [] , _ => trivial
  | [_], _ => trivial
  | x :: y :: t, h => by
    simp only [pathA, Bool.and_eq_true] at h
    refine ⟨?_, walk_of_pathA g hsym A hA (y :: t) h.2⟩
    have := hA _ (List.contains_iff_mem.mp h.1)
    rw [g_key g hsym] at this
    exact this

theorem len_le_of_sub : ∀ (F L : List (Nat × Nat)), nodupP F = true → (∀ x ∈ F, x ∈ L) → F.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | x :: F, L, hnd, hsub => by
    have hnd' : (!F.contains x && nodupP F) = true := hnd
    rw [Bool.and_eq_true] at hnd'
    have hx : x ∈ L := hsub x (List.mem_cons_self ..)
    have hF : ∀ y ∈ F, y ∈ L.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro e; subst e
        have : F.contains y = true := List.contains_iff_mem.mpr hy
        rw [this] at hnd'; exact absurd hnd'.1 (by decide)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have := len_le_of_sub F (L.erase x) hnd'.2 hF
    rw [List.length_erase_of_mem hx] at this
    have hpos : 0 < L.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem pchk_sound (n k : Nat) (ok : List Nat → Bool) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hk : nonedges n g ≤ k) : ∀ (t : PT) (A F : List (Nat × Nat)), Inv g A F → pchk n k ok A F t = true →
      ∃ w, ok w = true ∧ walk g w := by
  intro t
  induction t with
  | wit w =>
    intro A F hI h
    simp only [pchk, Bool.and_eq_true] at h
    exact ⟨w, h.1, walk_of_pathA g hsym A hI.1 w h.2⟩
  | cnt =>
    intro A F hI h
    simp only [pchk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnd, hin⟩, hlt⟩ := h
    exfalso
    have hsub : ∀ x ∈ F, x ∈ (allPairs n).filter (fun p => !g p.1 p.2) := by
      intro x hx
      rw [List.mem_filter]
      refine ⟨List.contains_iff_mem.mp (hin x hx), ?_⟩
      rw [hI.2 x hx]; rfl
    have := len_le_of_sub F _ hnd hsub
    unfold nonedges at hk
    omega
  | split a b l r ihl ihr =>
    intro A F hI h
    simp only [pchk, Bool.and_eq_true] at h
    cases hg : g a b with
    | true =>
      refine ihl ((a, b) :: A) F ⟨?_, hI.2⟩ h.1
      intro p hp
      rcases List.mem_cons.1 hp with e | e
      · subst e; exact hg
      · exact hI.1 p e
    | false =>
      refine ihr A ((a, b) :: F) ⟨hI.1, ?_⟩ h.2
      intro p hp
      rcases List.mem_cons.1 hp with e | e
      · subst e; exact hg
      · exact hI.2 p e

theorem pchk_top (n k : Nat) (ok : List Nat → Bool) (t : PT) (h : pchk n k ok [] [] t = true)
    (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hk : nonedges n g ≤ k) :
    ∃ w, ok w = true ∧ walk g w :=
  pchk_sound n k ok g hsym hk t [] [] ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩ h

end K4D10S.PC
end
