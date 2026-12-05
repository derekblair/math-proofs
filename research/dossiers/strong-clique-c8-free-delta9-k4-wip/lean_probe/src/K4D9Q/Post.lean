module

public import K4D9Q.Step

/-!
K4D9Q.Post — re-sorting the classes of a level inside an edge-count window (native, Neon review pending): every class of
`Lp` whose edge count lies in `[lo, hi]` carries a witness for the core list `cores'` (extending `cores`) and the class list
`Ls` (`postOK`); then `Good n cores Lp false h` with `lo ≤ e(h) ≤ hi` gives `Good n cores' Ls false h`.
-/

@[expose] public section
namespace K4D9Q
open K4D9C K4D9P

def postOK (n lo hi : Nat) (cores : List Core) (Ls : List (List Nat)) (g : List Nat) (w : Wit) : Bool :=
  decide (ec (adjR g) n < lo) || decide (hi < ec (adjR g) n) || witOK n cores Ls false g w

theorem post_step {n lo hi : Nat} {cores cores' : List Core} {Lp Ls : List (List Nat)} {h : Nat → Nat → Bool}
    (hn : 0 < n) (hs : Sym h n) (hg : Good n cores Lp false h) (hl : cores.length ≤ cores'.length)
    (hc : ∀ c < cores.length, cores'.getD c (0, []) = cores.getD c (0, [])) (hlo : lo ≤ ec h n) (hhi : ec h n ≤ hi)
    (hchk : ∀ j < Lp.length, ∃ w, postOK n lo hi cores' Ls (Lp.getD j []) w = true) : Good n cores' Ls false h := by
  rcases hg.mono_cores hl hc with hg | hg | ⟨hd, _⟩ | ⟨j, hj, σ, hσ, hiso⟩
  · exact Or.inl hg
  · exact Or.inr (Or.inl hg)
  · exact absurd hd (by decide)
  obtain ⟨w, hw⟩ := hchk j hj
  have hG : ∀ a < n, ∀ b < n, adjR (Lp.getD j []) a b = rl h σ a b := hiso
  have hec : ec (adjR (Lp.getD j [])) n = ec h n := by rw [ec_congr _ _ n hG, ec_rl h hσ hs]
  simp only [postOK, Bool.or_eq_true, decide_eq_true_eq] at hw
  rcases hw with (hw | hw) | hw
  · omega
  · omega
  · exact Good.of_rl hσ (witOK_good hn hw hG)

end K4D9Q
end
