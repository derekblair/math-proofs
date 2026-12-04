module

public import K4D9B.DL.Chk

/-!
K4D9B.DL.Ref — `Ref n D E A F`: no Bool graph `g ⊇ A` avoiding `F` satisfies the DeltaLe3 hypotheses `DHyp n D E g`
(degrees in `[4, D]`, degree sum ≥ 2E, none of the forbidden structures). `ref_of_chk` (a checked subtree) and `ref_split` (glue)
(native, Neon review pending; core Lean).
-/

@[expose] public section
namespace K4D9B.DL
open K4D10S.CS

structure DHyp (n D E : Nat) (g : Nat → Nat → Bool) : Prop where
  symm : ∀ a b, g a b = g b a
  loop : ∀ a, g a a = false
  lo : ∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length
  hi : ∀ v, v < n → ((List.range n).filter (g v)).length ≤ D
  cyc : ∀ c, cycF n g c = true → False
  k4 : ∀ a b, k4F n g a b = true → False
  k53 : ∀ a b, k53F n g a b = true → False
  d7 : ∀ s, d7F n g s = true → False
  esum : 2 * E ≤ ((List.range n).map (fun v => ((List.range n).filter (g v)).length)).sum

def Ref (n D E A F : Nat) : Prop := ∀ g : Nat → Nat → Bool, DHyp n D E g → Inv g A F → False

theorem ref_of_chk {n D E A F : Nat} (t : DT) (hn : n ≤ 16) (h : chkD n D E t A F = true) : Ref n D E A F :=
  fun g hg hI => chkD_sound n D E hn g hg.symm hg.loop hg.lo hg.hi hg.cyc hg.k4 hg.k53 hg.d7 hg.esum t A F hI h

theorem ref_split {n D E A F A' F' v w : Nat} (hv : v < 16) (hw : w < 16) (hA : add A v w = A') (hF : add F v w = F')
    (h1 : Ref n D E A' F) (h2 : Ref n D E A F') : Ref n D E A F := by
  intro g hg hI
  subst hA hF
  exact split_comb g hg.symm hv hw (h1 g hg) (h2 g hg) hI

/-- the star at vertex 0 on the listed vertices -/
def starL (l : List Nat) : Nat := l.foldl (fun A j => add A 0 j) 0

theorem has_foldl_star : ∀ (l : List Nat) (A x y : Nat), (∀ j ∈ l, j < 16) → x < 16 → y < 16 →
    (has (l.foldl (fun A j => add A 0 j) A) x y = true ↔ has A x y = true ∨ (x = 0 ∧ y ∈ l) ∨ (y = 0 ∧ x ∈ l))
  | [], A, x, y, _, _, _ => by simp
  | j :: t, A, x, y, hl, hx, hy => by
    have hj : j < 16 := hl j (List.mem_cons_self ..)
    rw [List.foldl_cons, has_foldl_star t (add A 0 j) x y (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hx hy,
      has_add (by omega) hj hx hy]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
    · rintro (h | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩) <;> simp_all

theorem has_starL (l : List Nat) (x y : Nat) (hl : ∀ j ∈ l, j < 16) (hx : x < 16) (hy : y < 16) :
    has (starL l) x y = true ↔ (x = 0 ∧ y ∈ l) ∨ (y = 0 ∧ x ∈ l) := by
  unfold starL; rw [has_foldl_star l 0 x y hl hx hy, has_zero]; simp

end K4D9B.DL
end
