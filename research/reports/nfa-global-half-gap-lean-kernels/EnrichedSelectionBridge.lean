import EnrichedSupportTags

namespace EnrichedSelectionBridge
open EnrichedSupportTags WeightedBlockWords WeightedBlockPathTransport GlobalGapWords
open BufferedGrowth BufferedWindows ExtractedWindowPieces SelectedWindowNotAll AcceptingCrossingCharge
open scoped BigOperators

variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

def projectMark (δ : A → Matrix Q Q ℕ) (period : ℕ) {w : List A}
    (x : Mark (enriched δ period) w) : Mark (supportTag δ) w where
  left := x.left
  start := x.start
  stop := x.stop
  right := x.right
  color := x.color.1
  left_lt := x.left_lt
  nonempty := x.nonempty
  right_lt := x.right_lt
  end_le := x.end_le
  leftTag := congrArg Prod.fst x.leftTag
  middleTag := congrArg Prod.fst x.middleTag
  rightTag := congrArg Prod.fst x.rightTag
  idem := congrArg Prod.fst x.idem

theorem mark_factors (w : List A) (p q : ℕ) (hpq : p ≤ q) :
    w.take p ++ BufferedWindows.slice w p q ++ w.drop q = w := by
  rw [← prefix_split w hpq]
  exact List.take_append_drop q w

/-- Literal selected marks with the exact SparseWordSelection output
give the all-high family, unchanged enriched support, and positive core. -/
theorem extract_growth (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t≤1)
    (I F : Finset Q) (period : ℕ) (w : List A) {k h d : ℕ}
    (hd : d+1 ≤ h) (h3 : 3≤h) (C : ℕ)
    (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^(d+1))
    (hacc : ∀ p, ∃ s∈I, ∃ u, 0 < word δ u s p)
    (hexit : ∀ p, ∃ t∈F, ∃ z, 0 < word δ z p t)
    (marks : Fin k → Mark (enriched δ period) w)
    (selected : Fin h ↪o Fin k) (pool : Finset (Fin k)) (V : Tag Q period)
    (hpool : ∀ i, selected i ∈ pool)
    (hord : ∀ i j, i<j → (marks i).right≤(marks j).left)
    (hkey : ∀ i ∈ pool, ∀ j ∈ pool,
      BufferedWindows.slice w (marks i).start (marks i).stop =
        BufferedWindows.slice w (marks j).start (marks j).stop ∧
      enriched δ period (w.take (marks i).start)=enriched δ period (w.take (marks j).start) ∧
      enriched δ period (w.drop (marks i).stop)=enriched δ period (w.drop (marks j).stop))
    (hgap : ∀ i j : Fin h, i<j →
      enriched δ period (BufferedWindows.slice w (marks (selected i)).stop (marks (selected j)).start)=V)
    (hcross : ∀ p : Accepted δ I F w,
      ((Finset.univ.map selected.toEmbedding) ∩ crossed pool
        (cutLeft δ ∘ projectMark δ period ∘ marks)
        (cutRight δ ∘ projectMark δ period ∘ marks) p).card < d+1) :
    ∃ l b v r : List A, b≠[] ∧
      (∀ n : ℕ, enriched δ period (literal l b v r (fun _ : Fin (n+1) => n+2)) =
        enriched δ period w) ∧
      ∀ n : ℕ, score δ I F (literal l b v r (fun _ : Fin (n+1) => n+2)) ≤
        C*(K l b v r (d+1))^(d+1)*(d+1)*(n+2)^(2*(d+1)-1) := by
  let i0 : Fin h := ⟨0,by omega⟩
  let i1 : Fin h := ⟨1,by omega⟩
  let i2 : Fin h := ⟨2,by omega⟩
  let X := fun i => marks (selected i)
  let x := X i0
  let y := X i1
  let z := X i2
  let l := w.take x.start
  let b := BufferedWindows.slice w x.start x.stop
  let v := BufferedWindows.slice w x.stop y.start
  let r := w.drop x.stop
  have hV : enriched δ period v=V := hgap i0 i1 (by change (0:ℕ)<1; omega)
  have hPairs : ∀ i j, i<j → HGap V (X i) (X j) := by
    intro i j hij
    exact ⟨hord _ _ (selected.strictMono hij),hgap i j hij⟩
  have HC (i j : Fin h) := hkey _ (hpool i) _ (hpool j)
  have hcol (i j : Fin h) : (X i).color=(X j).color :=
    (X i).middleTag.symm.trans ((congrArg (enriched δ period) (HC i j).1).trans (X j).middleTag)
  have H := identities_from_three (enriched_append δ period) x y z V
    (hPairs i0 i1 (by change (0:ℕ)<1; omega)) (hPairs i0 i2 (by change (0:ℕ)<2; omega))
    (hPairs i1 i2 (by change (1:ℕ)<2; omega)) (hcol i0 i1) (HC i0 i1).2.1 (HC i0 i1).2.2
  change enriched δ period b*enriched δ period b=enriched δ period b ∧
    V*V=V ∧ enriched δ period b*V=V ∧ V*enriched δ period b=V ∧
    enriched δ period l*V=enriched δ period l ∧ V*enriched δ period r=enriched δ period r at H
  rw [← hV] at H
  obtain ⟨hee,hvv,hev,hve,hlv,hvr⟩ := H
  have hle : enriched δ period l*enriched δ period b=enriched δ period l := by
    rw [show enriched δ period b=x.color from x.middleTag]
    exact prefix_absorbs (enriched δ period) (enriched_append δ period) w x
  have hb : b ≠ [] := by
    have hlen : b.length=x.stop-x.start := slice_length w x.nonempty.le (x.right_lt.le.trans x.end_le)
    have hx := x.nonempty
    intro E
    rw [E,List.length_nil] at hlen
    omega
  refine ⟨l,b,v,r,hb,?_,?_⟩
  · intro n
    rw [uniform_enriched δ period l b v r n (n+2) (by omega) hee hve hle hlv]
    exact congrArg _ (mark_factors w x.start x.stop x.nonempty.le)
  · intro n
    let marksP := projectMark δ period ∘ marks
    have hp : ∀ i j, i<j → HGap (supportTag δ v)
          (firstD δ hd marksP selected i) (firstD δ hd marksP selected j) := by
      intro i j hij
      have hh : Fin.castLE hd i < Fin.castLE hd j := hij
      obtain ⟨ha,hhg⟩ := hPairs _ _ hh
      exact ⟨ha,congrArg Prod.fst (hhg.trans hV.symm)⟩
    have hl : ∀ i, (firstD δ hd marksP selected i).color=supportTag δ b ∧
        supportTag δ (w.drop (firstD δ hd marksP selected i).stop)=supportTag δ r := by
      intro i
      exact ⟨congrArg Prod.fst ((hcol (Fin.castLE hd i) i0).trans x.middleTag.symm),
        congrArg Prod.fst (HC (Fin.castLE hd i) i0).2.2⟩
    exact all_high_from_selection δ hBool I F w hd C n hglobal hacc hexit marksP selected pool
      hpool hcross b v r hp hl (congrArg Prod.fst hee) (congrArg Prod.fst hvv)
      (congrArg Prod.fst hev) (congrArg Prod.fst hve) (congrArg Prod.fst hlv) (congrArg Prod.fst hvr)

#print axioms extract_growth
#print axioms projectMark
end EnrichedSelectionBridge
