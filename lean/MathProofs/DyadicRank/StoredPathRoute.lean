import MathProofs.DyadicRank.StoredPathPanel
import MathProofs.DyadicRank.StoredFlatHost

/-! The depth-first construction shares one frontier. Its reference
trace lists just one root per directed cut and is independent of q. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Panel Input)
open StoredFlat (panels)
variable {n A k : ℕ} {s t : Heap} {ps : List (Panel n)} {rs : List ℕ}

abbrev Forest (A : ℕ) (s : Heap) (ps : List (Panel n)) (rs : List ℕ) :=
  List.Forall₂ (PanelAt A s) ps rs

theorem forest_keep (h : Forest A s ps rs) (g : Step A s t k) : Forest A t ps rs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.keep (stable A n) g) ih

theorem forest_fits (h : Forest A s ps rs) : ∀ v ∈ rs, v < 2^A := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h.fits
    · exact ih v hv

theorem forest_append {qs : List (Panel n)} {ts : List ℕ}
    (h : Forest A s ps rs) (g : Forest A s qs ts) : Forest A s (ps++qs) (rs++ts) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

def build (A : ℕ) (N : Input n) : ℕ → List (Fin n) → Heap → List ℕ × Heap
  | 0, _, s => ([],s)
  | d+1, vs, s =>
    let a := panel A N (left vs) (right vs) s
    let b := panel A N (right vs) (left vs) a.2
    let l := build A N d (left vs) b.2
    let r := build A N d (right vs) l.2
    (a.1::b.1::(l.1++r.1),r.2)

set_option maxHeartbeats 1800000 in
theorem build_spec (hn : n ≤ 2^A) (N : Input n) (d : ℕ) (vs : List (Fin n))
    (hm : Room A s (Route.route N d vs).2) :
    let z := build A N d vs s
    let t := Route.route N d vs
    Step A s z.2 t.2 ∧ Forest A z.2 (panels n d t.1) z.1 := by
  induction d generalizing vs s with
  | zero => exact ⟨Step.refl A s,.nil⟩
  | succ d ih =>
    let a := (Route.panel N (left vs) (right vs)).2
    let b := (Route.panel N (right vs) (left vs)).2
    let l := (Route.route N d (left vs)).2
    let r := (Route.route N d (right vs)).2
    have he : a+b+l+r ≤ (Route.route N (d+1) vs).2 := by
      change a+b+l+r ≤ l+r+a+b+3*vs.length
      omega
    have hu := hm.less he
    have hv := hu.less (Nat.le_add_right _ _)
    have hw := hv.less (Nat.le_add_right _ _)
    obtain ⟨ha,ia⟩ := panel_spec hn N (left vs) (right vs) (hw.less (Nat.le_add_right _ _))
    obtain ⟨hb,ib⟩ := panel_spec hn N (right vs) (left vs) (ha.next hw)
    obtain ⟨hl,il⟩ := ih (left vs) ((ha.thenDo hb).next hv)
    obtain ⟨hr,ir⟩ := ih (right vs) (((ha.thenDo hb).thenDo hl).next hu)
    dsimp only
    rw [build,Route.route,panels]
    exact ⟨(((ha.thenDo hb).thenDo hl).thenDo hr).more he,
      .cons (ia.keep (stable A n) ((hb.thenDo hl).thenDo hr))
        (.cons (ib.keep (stable A n) (hl.thenDo hr)) (forest_append (forest_keep il hr) ir))⟩

end DyadicRank.StoredPath
