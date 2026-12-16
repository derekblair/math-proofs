import MathProofs.TomarPencil.PairKey
import MathProofs.TomarPencil.Placement

/-! One common labeling of a chart suffices, even though the four lists
occur in an entry-specific order. The test verifies the order and the
coverage of single rows of each of the four directions. -/
namespace TomarPencil
open ExactCover
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {G : Chart}

namespace Board.Naming
variable (N : B.Naming G)

theorem fits (h : B.Valid) (g : G.good = true) {i : Fin 4} {D : Tape}
    (t : G.accounts D i = true) : B.Fits N.key (N.star i) D := by
  refine ⟨N.number i,fun p _ => N.object_in g i p,?_⟩
  intro R a _
  obtain ⟨f,v,rfl⟩ := of_pool a
  obtain ⟨s,d⟩ := N.describe g v
  obtain ⟨j,k,r⟩ := G.lookup D i t s (N.hits h v d) (N.avoids v d)
  refine ⟨j,⟨N.pair_mask h d r,?_,?_⟩,D.flag k⟩
  · intro p
    rw [r.objects_iff]
    exact and_congr_right fun hp => N.code_iff g d r hp
  intro p hp
  rw [D.column_iff k]
  exact N.code_iff g d r hp

theorem fitsAll (h : B.Valid) (g : G.good = true) {ts : List Tape} {dirs : List (Fin 4)}
    (t : G.allRows ts dirs = true) : B.FitsAll N.key ts (dirs.map N.star) := by
  induction ts generalizing dirs with
  | nil => cases dirs <;> simp [Chart.allRows,FitsAll] at *
  | cons d ds ih =>
    cases dirs with
    | nil => contradiction
    | cons i is =>
      rw [Chart.allRows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
      refine ⟨?_,N.fits h g t.1.2,ih t.2⟩
      intro w
      obtain ⟨j,k,e⟩ := List.mem_map.mp w
      exact t.1.1 (N.star.injective e ▸ k)

end Board.Naming

abbrev Atlas := List (Chart × List (Fin 4))

namespace Atlas

def verifies (charts : Atlas) (cs : Book) :=
  (charts.length == cs.length) && (charts.zip cs).all fun t =>
    t.1.1.good && t.1.1.allRows t.2.1 t.1.2

def Contains (charts : Atlas) (G : Chart) := ∃ dirs, (G,dirs) ∈ charts

def Sound (charts : Atlas) (cs : Book) : Prop :=
  ∀ G, charts.Contains G → G.good = true ∧ ∃ c ∈ cs, ∃ ds, G.allRows c.1 ds = true

theorem sound {charts : Atlas} {cs : Book} (h : verifies charts cs = true) :
    charts.Sound cs := by
  rintro G ⟨dirs,k⟩
  rw [verifies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have e := List.map_fst_zip h.1.le
  obtain ⟨⟨a,b⟩,t,r⟩ := List.mem_map.mp (show (G,dirs) ∈ (charts.zip cs).map Prod.fst by
    rw [e]; exact k)
  change a = _ at r
  subst a
  have z := Bool.and_eq_true_iff.mp (h.2 _ t)
  exact ⟨z.1,b,List.of_mem_zip t |>.2,dirs,z.2⟩

theorem Sound.append {a b : Atlas} {u v : Book} (x : a.Sound u) (y : b.Sound v) :
    (a ++ b).Sound (u ++ v) := by
  rintro G ⟨d,h⟩
  rcases List.mem_append.mp h with k|k
  · obtain ⟨g,c,hc,t⟩ := x G ⟨d,k⟩
    exact ⟨g,c,List.mem_append.mpr (Or.inl hc),t⟩
  obtain ⟨g,c,hc,t⟩ := y G ⟨d,k⟩
  exact ⟨g,c,List.mem_append.mpr (Or.inr hc),t⟩

end Atlas

/-- The layout labels to be matched are the endpoints of grid cells.
There is no comparison of choices or row tables in this statement. -/
def Named (P L : Type*) [DecidableEq P] [DecidableEq L] (charts : Atlas) : Prop :=
  ∀ t ∈ Tiles.remaining, ∀ B : Board P L, B.Sieved → B.HasType t → B.Drawn →
    ∃ G, charts.Contains G ∧ Nonempty (B.Naming G)

theorem labels_of_named {charts : Atlas} {cs : Book} (a : charts.Sound cs)
    (n : Named P L charts) : LabelCensus P L cs := by
  intro t ht B s k u
  obtain ⟨G,c,⟨N⟩⟩ := n t ht B s k u
  obtain ⟨g,v,hv,dirs,w⟩ := a G c
  exact ⟨v,hv,N.key,dirs.map N.star,N.fitsAll s.valid g w⟩

end TomarPencil
