import MathProofs.HasseJump.SignedTransferLegal

/-! # Transporting signed optimum sets through retained names

The restriction of a legal selection preserves its score. Every legal
selection on the smaller order lifts, and support forces uniqueness of
that lift. This gives a bijection of winners even when either type is empty.
-/

namespace HasseJump.Clique.Active
open Finset SignedDecisions

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {R : V → V → Prop} {T : W → W → Prop}
  [DecidableRel R] [DecidableRel T] [IsStrictOrder V R] [IsStrictOrder W T]
  {w : V × V → ℤ} {v : W × W → ℤ} {name : W → V}
  (inj : Function.Injective name)
  (down : ∀ S, Legal R w S → Legal T v (readback name S))
  (support : ∀ S, Legal R w S → ∀ a b, S a b = true →
    (∃ i, name i = a) ∧ ∃ j, name j = b)
  (up : ∀ U, Legal T v U → ∃ S, Legal R w S ∧ readback name S = U)
  (weight : ∀ S, Legal R w S → ∀ i j, S (name i) (name j) = true →
    v (i,j) = w (name i,name j))

include inj down support up weight

theorem readback_mem_iff {S : Selection V} (s : Legal R w S) :
    S ∈ winners w R ↔ readback name S ∈ winners v T := by
  rw [mem_winner,mem_winner]
  constructor
  · rintro ⟨_,best⟩
    refine ⟨down S s,?_⟩
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := up Y hy
    rw [score_readback support inj weight hx,score_readback support inj weight s]
    exact best X hx
  · rintro ⟨_,best⟩
    refine ⟨s,?_⟩
    intro X hx
    have h := best _ (down X hx)
    rw [score_readback support inj weight hx,score_readback support inj weight s] at h
    exact h

theorem transfer_bij :
    Set.BijOn (readback name) (↑(winners w R)) (↑(winners v T)) := by
  refine ⟨?_,?_,?_⟩
  · intro S h
    have legal := winner_legal (show S ∈ winners w R from h)
    exact (readback_mem_iff inj down support up weight legal).mp h
  · intro S h U g e
    exact readback_inj support (winner_legal (show S ∈ winners w R from h))
      (winner_legal (show U ∈ winners w R from g)) e
  · intro Y h
    obtain ⟨X,hx,rfl⟩ := up Y (winner_legal (show Y ∈ winners v T from h))
    exact ⟨X,(readback_mem_iff inj down support up weight hx).mpr h,rfl⟩

theorem transfer :
    (winners w R).card = (winners v T).card := by
  obtain ⟨maps,one,onto⟩ := transfer_bij inj down support up weight
  exact card_bij (fun S _ => readback name S) (fun _ h => maps h)
    (fun _ h _ g eq => one h g eq) (fun _ h => onto h)

theorem transfer_value :
    maxSel (clip w) (coversB R) = maxSel (clip v) (coversB T) := by
  obtain ⟨S,ok,eq,upper⟩ := clipped_optimum w R
  have win : S ∈ winners w R :=
    (mem_winners w R S).mpr ⟨ok,fun Y h => (upper Y h).trans_eq eq.symm⟩
  have legal := winner_legal win
  have h := (readback_mem_iff inj down support up weight legal).mp win
  rw [winners,mem_filter] at h
  have same := h.2.2
  rw [score_readback support inj weight legal,eq] at same
  exact Int.ofNat_inj.mp same

end HasseJump.Clique.Active
