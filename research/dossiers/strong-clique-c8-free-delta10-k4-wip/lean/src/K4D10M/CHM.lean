module

public import Mathlib.Tactic.IntervalCases
public import K4D10M.Bridge
public import K4D10S.CH.N9L9
public import K4D10S.CH.N10L9
public import K4D10S.CH.N10L10
public import K4D10S.CH.N11L9
public import K4D10S.CH.N11L10
public import K4D10S.CH.N11L11
public import K4D10S.CH.N12L9
public import K4D10S.CH.N12L10
public import K4D10S.CH.N12L11
public import K4D10S.CH.N12L12
public import K4D10S.CH.N13L9
public import K4D10S.CH.N13L10
public import K4D10S.CH.N13L11
public import K4D10S.CH.N13L12
public import K4D10S.CH.N13L13

/-!
K4D10M.CHM — Lemma CH(n), 9 ≤ n ≤ 13, for Mathlib graphs (native, Neon review pending): a graph on `Fin n` with minimum
degree ≥ 4 and no copy of `cycleGraph 8` has no copy of `cycleGraph L` for 9 ≤ L ≤ n.
-/

public section
namespace K4D10M
open SimpleGraph

theorem chM (n : ℕ) (hn9 : 9 ≤ n) (hn : n ≤ 13) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hδ : ∀ v, 4 ≤ G.degree v) (hfree : ¬ cycleGraph 8 ⊑ G) (L : ℕ) (hL9 : 9 ≤ L) (hLn : L ≤ n) :
    ¬ cycleGraph L ⊑ G := by
  intro hc
  obtain ⟨g, hs, hl, hd, hf, hcy⟩ := relabel_g G hδ hfree L (by omega) hLn hc
  clear hc hfree hδ
  revert g
  interval_cases n <;> interval_cases L <;> intro g hs hl hd hf hcy <;>
    first | exact K4D10S.CS.N9L9.ch g hs hl hd hf hcy | exact K4D10S.CS.N10L9.ch g hs hl hd hf hcy | exact K4D10S.CS.N10L10.ch g hs hl hd hf hcy | exact K4D10S.CS.N11L9.ch g hs hl hd hf hcy | exact K4D10S.CS.N11L10.ch g hs hl hd hf hcy | exact K4D10S.CS.N11L11.ch g hs hl hd hf hcy | exact K4D10S.CS.N12L9.ch g hs hl hd hf hcy | exact K4D10S.CS.N12L10.ch g hs hl hd hf hcy | exact K4D10S.CS.N12L11.ch g hs hl hd hf hcy | exact K4D10S.CS.N12L12.ch g hs hl hd hf hcy | exact K4D10S.CS.N13L9.ch g hs hl hd hf hcy | exact K4D10S.CS.N13L10.ch g hs hl hd hf hcy | exact K4D10S.CS.N13L11.ch g hs hl hd hf hcy | exact K4D10S.CS.N13L12.ch g hs hl hd hf hcy | exact K4D10S.CS.N13L13.ch g hs hl hd hf hcy

end K4D10M
end
