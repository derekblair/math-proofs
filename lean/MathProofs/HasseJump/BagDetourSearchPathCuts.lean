import MathProofs.HasseJump.BagDetourSearchPath

/-! # Discharging the path finder and separation premises

For a pair of fixed terminals the same table at two different depths
suffices. Use L to branch and to certify the restoration paths.
Use n to exclude any connection, including ones too long to branch on.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ} (G : Fin n → Fin n → Bool) (s t : Fin n)

def residual (L : ℕ) : Finder n :=
  fun X => (fetch (layers G t X L) s).map List.toFinset

theorem finds_residual (L : ℕ) : Finds (paths G s t) L (residual G s t L) := by
  constructor
  · intro X P eq
    rw [residual] at eq
    obtain ⟨u,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨route,free,small,best⟩ := shortest hit
    obtain ⟨a,b,nd⟩ := best.simple route free
    exact ⟨⟨u,route,a,b,nd,rfl⟩,(List.toFinset_card_le u).trans small,
      fun x hx => free x (List.mem_toFinset.mp hx)⟩
  intro X P valid small avoids
  obtain ⟨u,route,_,_,nd,rfl⟩ := valid
  rw [List.toFinset_card_of_nodup nd] at small
  have free : Clear X u := fun x hx => avoids x (List.mem_toFinset.mpr hx)
  have hit := seen route free small
  rw [residual]
  cases e : fetch (layers G t X L) s with
  | none => exact (hit e).elim
  | some v => exact fun no => by cases no

def disconnected (X : Area n) := decide (residual G s t n X = none)

theorem disconnected_iff (X : Area n) :
    disconnected G s t X = true ↔ Separates (paths G s t) X := by
  rw [disconnected,decide_eq_true_eq]
  refine ⟨?_,(finds_residual G s t n).stop⟩
  intro stop P valid
  by_contra! misses
  have bound : P.card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ P
  exact (finds_residual G s t n).detects X P valid bound misses stop

def separators (k L : ℕ) := kept (residual G s t L) (disconnected G s t) k

theorem mem_separators (k L : ℕ) (S : Area n) :
    S ∈ separators G s t k L ↔
      S.card ≤ k ∧ Separates (paths G s t) S ∧ Witnesses (paths G s t) L S :=
  mem_kept (finds_residual G s t L) (disconnected_iff G s t)

theorem card_separators (k L : ℕ) :
    (separators G s t k L).card ≤ (max 1 L)^k :=
  card_kept (finds_residual G s t L) (disconnected G s t) k

theorem minimal_separators {k L : ℕ} {S : Area n} (h : S ∈ separators G s t k L)
    {X : Area n} (sub : X ⊂ S) : ¬ Separates (paths G s t) X :=
  ((mem_separators G s t k L S).mp h).2.2.minimal sub

/-- No terminal can pass a restoration test. -/
theorem proper_separators {k L : ℕ} {S : Area n} (h : S ∈ separators G s t k L) :
    s ∉ S ∧ t ∉ S := by
  obtain ⟨_,cut,w⟩ := (mem_separators G s t k L S).mp h
  have internal (x) (hx : x ∈ S) : x ≠ s ∧ x ≠ t := by
    obtain ⟨P,ok,_,off⟩ := w x hx
    obtain ⟨y,hy,inS⟩ := cut P ok
    have same : y = x := by
      by_contra ne
      exact off y hy (mem_erase.mpr ⟨ne,inS⟩)
    subst y
    obtain ⟨l,_,a,b,_,rfl⟩ := ok
    have mem := List.mem_toFinset.mp hy
    exact ⟨fun eq => a (eq ▸ mem),fun eq => b (eq ▸ mem)⟩
  exact ⟨fun e => (internal s e).1 rfl,fun e => (internal t e).2 rfl⟩

end HasseJump.Frontier.Detour
