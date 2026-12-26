import URMObstruction
import MathProofs.URMTreewidth.Certificate

/- Each occurrence of the original simple graph is its unordered edge.
No orientation is chosen by the path test. -/
namespace URMForestLift.Reduction.Graph
open URMTreewidth Piece
variable {V : Type}

theorem orientable (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨(x,y),rfl⟩

noncomputable def ends (e : Sym2 V) := Classical.choose (orientable e)

theorem pair (e : Sym2 V) : s((ends e).1,(ends e).2) = e :=
  Classical.choose_spec (orientable e)

theorem orientation (x y : V) :
    (x = (ends s(x,y)).1 ∧ y = (ends s(x,y)).2) ∨
    (x = (ends s(x,y)).2 ∧ y = (ends s(x,y)).1) :=
  Sym2.eq_iff.mp (pair s(x,y)).symm

variable [DecidableEq V] (M : Finset (Sym2 V)) (r : V → ℚ)

def flag (e : Sym2 V) := decide (e ∈ M)
noncomputable def data := scored ends (flag M) r

theorem chosen (e : Sym2 V) : (data M r).selected ((data M r).weight e) ↔ e ∈ M := by
  rw [data,selected_iff,flag,decide_eq_true_eq]

theorem threshold (e : Sym2 V) (t : ℚ) :
    toLex (t,false) ≤ (data M r).weight e ↔ t ≤ r (ends e).1 ∧ t ≤ r (ends e).2 := by
  rw [Prod.Lex.le_iff']
  change (t ≤ min (r (ends e).1) (r (ends e).2) ∧
    (t = min (r (ends e).1) (r (ends e).2) → false ≤ !flag M e)) ↔ _
  cases flag M e <;> simp [le_min_iff]

theorem selected_score {e : Sym2 V} (he : e ∈ M)
    (eq : r (ends e).1 = r (ends e).2) :
    (data M r).weight e = toLex (r (ends e).1,false) := by
  simp [data,scored,flag,he,eq]

variable (G : SimpleGraph V) (E : Set (Sym2 V)) (A : Finset V)

/-- Only activity restricts edge introduction. The selectable mask
does not appear in the threshold graph. -/
noncomputable def live := induced ends (↑A : Set V) E

theorem step_iff (sub : E ⊆ G.edgeSet) (i : Sym2 V) (t : ℚ) (x y : V) :
    Step ends (fun e => e ∈ live E A ∧ toLex (t,false) ≤ (data M r).weight e ∧ e ≠ i) x y ↔
    ReachStep G (E \ {i}) A r t x y := by
  constructor
  · rintro ⟨e,⟨⟨he,hx,hy⟩,w,ne⟩,dir⟩
    obtain ⟨l,h⟩ := (threshold M r e t).mp w
    have adj : G.Adj (ends e).1 (ends e).2 := G.mem_edgeSet.mp (by rw [pair]; exact sub he)
    have mem : s((ends e).1,(ends e).2) ∈ E \ {i} := by rw [pair]; exact ⟨he,ne⟩
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy,mem,adj,l,h⟩
    · exact ⟨hy,hx,by rw [Sym2.eq_swap]; exact mem,adj.symm,h,l⟩
  · rintro ⟨hx,hy,⟨he,ne⟩,_,l,h⟩
    refine ⟨s(x,y),⟨?_,(threshold M r _ t).mpr ?_,ne⟩,orientation x y⟩
    · refine ⟨he,?_⟩
      rcases orientation x y with ⟨u,v⟩|⟨u,v⟩
      · rw [← u,← v]; exact ⟨hx,hy⟩
      · rw [← u,← v]; exact ⟨hy,hx⟩
    · rcases orientation x y with ⟨u,v⟩|⟨u,v⟩
      · rw [← u,← v]; exact ⟨l,h⟩
      · rw [← u,← v]; exact ⟨h,l⟩

theorem bypass_iff (sub : E ⊆ G.edgeSet) {i : Sym2 V} (hi : i ∈ M)
    (eq : r (ends i).1 = r (ends i).2) :
    Bypass ends (data M r).weight (live E A) i ↔
      ReachAt G (E \ {i}) A r (r (ends i).1) (ends i).1 (ends i).2 := by
  unfold Bypass
  rw [selected_score M r hi eq]
  unfold Path ReachAt
  have step := step_iff M r G E A sub i (r (ends i).1)
  constructor
  · intro h
    exact Relation.ReflTransGen.mono (fun x y => (step x y).mp) _ _ h
  · intro h
    exact Relation.ReflTransGen.mono (fun x y => (step x y).mpr) _ _ h

end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.orientable
#print axioms URMForestLift.Reduction.Graph.pair
#print axioms URMForestLift.Reduction.Graph.orientation
#print axioms URMForestLift.Reduction.Graph.chosen
#print axioms URMForestLift.Reduction.Graph.threshold
#print axioms URMForestLift.Reduction.Graph.selected_score
#print axioms URMForestLift.Reduction.Graph.step_iff
#print axioms URMForestLift.Reduction.Graph.bypass_iff
