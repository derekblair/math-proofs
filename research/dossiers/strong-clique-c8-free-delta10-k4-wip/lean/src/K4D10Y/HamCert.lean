module

public import K4D10S.PathOKN

/-!
K4D10Y.HamCert — PathCert with an extra degree leaf, with a SOUNDNESS PROOF (core Lean; native, Neon review pending).
Tree `HT`: `wit w` (w satisfies ok, consecutive pairs known edges), `cnt` (more than k known non-edges), `deg v`
(at least D known non-edges at v), `split a b l r`. `hchk_sound`: if g is symmetric, has ≤ k non-edges and every v has
< D non-edges, then `hchk n k D ok [] [] t = true` gives a walk w with ok w.
`ok8`: a closed walk [c0, …, c7, c0] through 8 distinct vertices < 8 (a Hamilton cycle on 0…7).
-/

@[expose] public section
namespace K4D10Y.HC
open K4D10S.PC

inductive HT
  | wit (w : List Nat)
  | cnt
  | deg (v : Nat)
  | split (a b : Nat) (l r : HT)

def atV (v : Nat) (p : Nat × Nat) : Bool := p.1 == v || p.2 == v

def hchk (n k D : Nat) (ok : List Nat → Bool) : List (Nat × Nat) → List (Nat × Nat) → HT → Bool
  | A, _, .wit w => ok w && pathA A w
  | _, F, .cnt => nodupP F && F.all (fun p => (allPairs n).contains p) && decide (k < F.length)
  | _, F, .deg v => nodupP (F.filter (atV v)) && F.all (fun p => (allPairs n).contains p) &&
      decide (D ≤ (F.filter (atV v)).length)
  | A, F, .split a b l r => hchk n k D ok ((a, b) :: A) F l && hchk n k D ok A ((a, b) :: F) r

def nonedgesAt (n : Nat) (g : Nat → Nat → Bool) (v : Nat) : Nat :=
  ((allPairs n).filter (fun p => atV v p && !g p.1 p.2)).length

theorem nodupP_filter (q : Nat × Nat → Bool) : ∀ F : List (Nat × Nat), nodupP F = true → nodupP (F.filter q) = true
  | [], _ => rfl
  | x :: t, h => by
    have h' : (!t.contains x && nodupP t) = true := h
    rw [Bool.and_eq_true] at h'
    have ih := nodupP_filter q t h'.2
    by_cases hq : q x = true
    · rw [List.filter_cons_of_pos hq]
      show (!(t.filter q).contains x && nodupP (t.filter q)) = true
      rw [ih, Bool.and_true]
      cases hc : (t.filter q).contains x
      · rfl
      · exfalso
        have := List.contains_iff_mem.mp hc
        have : t.contains x = true := List.contains_iff_mem.mpr (List.mem_filter.1 this).1
        rw [this] at h'; exact absurd h'.1 (by decide)
    · rw [List.filter_cons_of_neg hq]; exact ih

theorem hchk_sound (n k D : Nat) (ok : List Nat → Bool) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hk : nonedges n g ≤ k) (hD : ∀ v, nonedgesAt n g v < D) : ∀ (t : HT) (A F : List (Nat × Nat)), Inv g A F →
      hchk n k D ok A F t = true → ∃ w, ok w = true ∧ walk g w := by
  intro t
  induction t with
  | wit w =>
    intro A F hI h
    simp only [hchk, Bool.and_eq_true] at h
    exact ⟨w, h.1, walk_of_pathA g hsym A hI.1 w h.2⟩
  | cnt =>
    intro A F hI h
    simp only [hchk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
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
  | deg v =>
    intro A F hI h
    simp only [hchk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnd, hin⟩, hlt⟩ := h
    exfalso
    have hsub : ∀ x ∈ F.filter (atV v), x ∈ (allPairs n).filter (fun p => atV v p && !g p.1 p.2) := by
      intro x hx
      obtain ⟨hxF, hxv⟩ := List.mem_filter.1 hx
      rw [List.mem_filter]
      refine ⟨List.contains_iff_mem.mp (hin x hxF), ?_⟩
      rw [hxv, hI.2 x hxF]; rfl
    have := len_le_of_sub _ _ hnd hsub
    have := hD v
    unfold nonedgesAt at this
    omega
  | split a b l r ihl ihr =>
    intro A F hI h
    simp only [hchk, Bool.and_eq_true] at h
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

theorem hchk_top (n k D : Nat) (ok : List Nat → Bool) (t : HT) (h : hchk n k D ok [] [] t = true)
    (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hk : nonedges n g ≤ k) (hD : ∀ v, nonedgesAt n g v < D) :
    ∃ w, ok w = true ∧ walk g w :=
  hchk_sound n k D ok g hsym hk hD t [] [] ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩ h

def ok8 (w : List Nat) : Bool :=
  w.length == 9 && w.head? == w.getLast? && nodupN w.tail && w.all (· < 8)

end K4D10Y.HC
end
