import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Girth.Rules
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage

/-!
# Rooting a search at the shortest cycle

After excluding triangles we consider cycles of lengths five, six and
seven in order. A cycle of length four or eight would already suffice.
The last case starts from just one edge and forbids all shorter cycles
through length eight. No assumption on diameter is used.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Girth

open SimpleGraph Completion Orders17

variable {n g : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def ring (g : ℕ) : List (ℕ × ℕ) :=
  (List.range g).map fun i => (i, if i + 1 = g then 0 else i + 1)

/-- The centre has precisely the displayed neighbours. Other high vertices
need neither a degree cap nor a prescribed position. -/
noncomputable def highStart (n d t : ℕ) : State :=
  (pairListMask n (Royle15.ddEdgesH1 d t), 0, 1)

def AtHigh (n d : ℕ) : Prop :=
  ∀ t, 1 ≤ t → 2 * t ≤ d → 1 + 3 * d - 2 * t ≤ n → Refuted n 0 (highStart n d t)

def AtCycle (n g : ℕ) : Prop := Refuted n g (ddInit n (ring g) [])

structure WithoutTriangles (n : ℕ) : Prop where
  five : AtCycle n 5
  six : AtCycle n 6
  seven : AtCycle n 7
  edge : Refuted n 9 (ddInit n [(0,1)] [])

theorem empty_symmetric : SymmetricMask n 0 := by
  intro i j h
  rw [pb_zero] at h
  contradiction

/-- Give a prescribed list of distinct vertices the first consecutive labels. -/
theorem refute_prefix {es : List (ℕ × ℕ)} (h : Refuted n g (ddInit n es []))
    (hG : Model g G) {L : List (Fin n)} (hd : L.Nodup)
    (hr : ∀ p ∈ es, p.1 < L.length ∧ p.2 < L.length)
    (he : ∀ p ∈ es, ∀ (hi : p.1 < L.length) (hj : p.2 < L.length),
      G.Adj L[p.1] L[p.2]) : False := by
  classical
  let e := (finCongr (Fintype.card_fin n).symm).trans (m17EquivOfPrefix L hd)
  have hL : L.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hd]
    simpa using Finset.card_le_univ L.toFinset
  have ee (i : ℕ) (hi : i < L.length) (hi' : i < n) : e ⟨i,hi'⟩ = L[i] :=
    m17EquivOfPrefix_lt L hd hi (by simpa)
  apply h _ (hG.of_iso (comapIso G e)) _ empty_symmetric
  refine ddInit_inv (NonE := []) (fun p hp => ⟨(hr p hp).1.trans_le hL,(hr p hp).2.trans_le hL⟩)
    (fun _ h => nomatch h) ?_ (fun _ h => nomatch h)
  intro p hp hi hj
  change G.Adj (e ⟨p.1,hi⟩) (e ⟨p.2,hj⟩)
  rw [ee _ (hr p hp).1, ee _ (hr p hp).2]
  exact he p hp _ _

theorem AtCycle.exclude (h : AtCycle n g) (hG : Model g G) :
    ¬HasCycleOfLength G g := by
  rintro ⟨x,p,hp,hg⟩
  let L := (List.range g).map p.getVert
  have len : L.length = g := by simp [L]
  have hd : L.Nodup := by
    apply List.nodup_range.map_on
    intro i hi j hj
    rw [List.mem_range] at hi hj
    exact hp.getVert_injOn' (show i ≤ p.length - 1 by omega)
      (show j ≤ p.length - 1 by omega)
  refine refute_prefix h hG hd ?_ ?_
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hi
    dsimp only
    split <;> omega
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  rw [List.mem_range] at hi
  intro _ _
  simp only [L, List.getElem_map, List.getElem_range]
  have ha := p.adj_getVert_succ (i := i) (by omega)
  split
  · rename_i hlast
    rw [hlast, ← hg, p.getVert_length] at ha
    rwa [p.getVert_zero]
  · exact ha

/-- The four refutations exclude every model with an edge and no triangle. -/
theorem WithoutTriangles.exclude (h : WithoutTriangles n) (hG : Model 0 G)
    (hn : ¬HasCycleOfLength G 3) {x y : Fin n} (he : G.Adj x y) : False := by
  have h4 : ¬HasCycleOfLength G 4 := fun hc => hG.avoids hc.hasDyadicCycle_of_four
  have h8 : ¬HasCycleOfLength G 8 := fun hc => hG.avoids hc.hasDyadicCycle_of_eight
  have hm (g : ℕ) (hg : 3 < g) (hh : ∀ k, 3 ≤ k → k < g → ¬HasCycleOfLength G k) :
      Model g G :=
    ⟨hG.lower,hG.independent,hG.avoids,hh,fun h => by omega⟩
  have h5 := h.five.exclude (hm 5 (by decide) (by
    intro k hk hk'
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact hn
    · exact h4))
  have h6 := h.six.exclude (hm 6 (by decide) (by
    intro k hk hk'
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl <;> assumption))
  have h7 := h.seven.exclude (hm 7 (by decide) (by
    intro k hk hk'
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl <;>
      assumption))
  have h9 := hm 9 (by decide) (by
    intro k hk hk'
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine refute_prefix h.edge h9 (L := [x,y]) (by simp [he.ne]) (by simp) ?_
  simpa using he

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Girth
