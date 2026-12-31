import MathProofs.HasseJump.BagDetourCuts
import MathProofs.HasseJump.BagCell

/-! # One search over many terminal pairs

Use the first successful bounded query. All pairs must be blocked by
the final cut, but a different pair may certify each restoration.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset
open Exact (row row_set)

variable {n : ℕ}

abbrev PairsOf (n : ℕ) := List (Fin n × Fin n)

def pairs (A B : Area n) : PairsOf n :=
  (row A).flatMap fun a => (row B).map fun b => (a,b)

theorem mem_pairs {a b : Fin n} {A B : Area n} :
    (a,b) ∈ pairs A B ↔ a ∈ A ∧ b ∈ B := by
  have mem (v : Fin n) (W : Area n) : v ∈ row W ↔ v ∈ W := by
    rw [← List.mem_toFinset,row_set]
  rw [pairs,List.mem_flatMap]
  constructor
  · rintro ⟨u,mu,hit⟩
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨(mem _ _).mp mu,(mem _ _).mp mv⟩
  rintro ⟨ma,mb⟩
  exact ⟨a,(mem _ _).mpr ma,List.mem_map.mpr ⟨b,(mem _ _).mpr mb,rfl⟩⟩

def family (G : Fin n → Fin n → Bool) (ps : PairsOf n) (P : Area n) :=
  ∃ a b, (a,b) ∈ ps ∧ paths G a b P

def probe (G : Fin n → Fin n → Bool) (L : ℕ) : PairsOf n → Finder n
  | [] => fun _ => none
  | (a,b) :: ps => fun X =>
    match residual G a b L X with
    | some P => some P
    | none => probe G L ps X

theorem finds (G : Fin n → Fin n → Bool) (L : ℕ) (ps : PairsOf n) :
    Finds (family G ps) L (probe G L ps) := by
  induction ps with
  | nil =>
    constructor
    · intro X P e; cases e
    rintro X P ⟨a,b,m,_⟩
    cases m
  | cons ab ps ih =>
    obtain ⟨a,b⟩ := ab
    have good := finds_residual G a b L
    constructor
    · intro X P hit
      simp only [probe] at hit
      cases e : residual G a b L X with
      | none =>
        simp only [e] at hit
        obtain ⟨⟨u,v,m,p⟩,sz,ok⟩ := ih.reports X P hit
        exact ⟨⟨u,v,List.mem_cons_of_mem _ m,p⟩,sz,ok⟩
      | some Q =>
        simp only [e] at hit
        have eq : Q = P := Option.some.inj hit
        subst Q
        obtain ⟨p,sz,ok⟩ := good.reports X P e
        exact ⟨⟨a,b,List.mem_cons_self,p⟩,sz,ok⟩
    rintro X P ⟨u,v,m,p⟩ sz away
    simp only [probe]
    cases e : residual G a b L X with
    | some Q => exact fun no => by cases no
    | none =>
      rcases List.mem_cons.mp m with eq | tail
      · cases eq
        exact (good.detects X P p sz away e).elim
      exact ih.detects X P ⟨u,v,tail,p⟩ sz away

/-- The unfiltered leaves suffice for the boundary table. -/
def leaves (G : Fin n → Fin n → Bool) (A B : Area n) (k L : ℕ) :=
  search (probe G L (pairs A B)) k ∅

theorem leaves_card (G : Fin n → Fin n → Bool) (A B : Area n) (k L : ℕ) :
    (leaves G A B k L).card ≤ (max 1 L)^k := by
  refine card_search ?_ (le_max_left 1 L) k ∅
  intro X P hit
  exact ((finds G L (pairs A B)).bounded X P hit).trans (le_max_right _ _)

theorem probe_visits (G : Fin n → Fin n → Bool) (A B : Area n) (k L : ℕ) :
    visits (probe G L (pairs A B)) k ∅ ≤ (k+1)*(max 1 L)^k := by
  refine visits_le ?_ (le_max_left 1 L) k ∅
  intro X P hit
  exact ((finds G L (pairs A B)).bounded X P hit).trans (le_max_right _ _)

theorem leaves_complete {G : Fin n → Fin n → Bool} {A B S : Area n} {k L : ℕ}
    (block : ∀ a ∈ A, ∀ b ∈ B, Separates (paths G a b) S)
    (restore : Witnesses (family G (pairs A B)) L S) (small : S.card ≤ k) :
    S ∈ leaves G A B k L := by
  have cut : Separates (family G (pairs A B)) S := by
    rintro P ⟨a,b,m,p⟩
    obtain ⟨ma,mb⟩ := mem_pairs.mp m
    exact block a ma b mb P p
  exact complete (((finds G L _).target_iff cut).mpr restore) small

end HasseJump.Frontier.Detour.Patch
