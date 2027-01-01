import MathProofs.Erdos151.RamseyCutNumbering

/-! Evaluate the degree and the neighbor degree sum before supplying
any permutation certificate. Each occurrence of a spoke has its own
slot, even when two masks are equal. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Slots99
open Slot

def slots (g xs : List ℕ) : Finset Slot :=
  insert root (((range g.length).image inner) ∪ ((range xs.length).image spoke))

def neighborhood (g xs : List ℕ) (a : Slot) :=
  (slots g xs).filter fun b => link g xs a b = true

def degree (g xs : List ℕ) (a : Slot) := (neighborhood g xs a).card

def total (g xs : List ℕ) (a : Slot) :=
  ∑ b ∈ neighborhood g xs a, degree g xs b

theorem legal {g xs : List ℕ} {a : Slot} : a ∈ slots g xs ↔ valid g xs a = true := by
  cases a <;> simp [slots,valid,mem_image]

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {ws : List V} {p : V → ℕ} {k : ℕ}

private theorem full (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (allW : ws.toFinset = neighborsIn G S v) (p : V → ℕ) :
    (slots g (ws.map p)).image (value v f ws) = S := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ i => point m r allW (p := p) (legal.mp i)) ?_
  intro x i
  by_cases e : x = v
  · exact mem_image.mpr ⟨root,legal.mpr rfl,e.symm⟩
  by_cases near : G.Adj v x
  · have j : x ∈ ws.toFinset := allW.symm ▸ mem_neighbors.mpr ⟨i,near⟩
    obtain ⟨t,l,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp j)
    refine mem_image.mpr ⟨spoke t,legal.mpr (by simpa [valid] using l),?_⟩
    rw [value,← List.getElem_eq_getD (h := l),eq]
  obtain ⟨t,l,eq⟩ := r.onto x (mem_dual.mpr ⟨i,e,near⟩)
  exact mem_image.mpr ⟨inner t,legal.mpr (decide_eq_true l),eq⟩

theorem read (h : Thin G S k) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    (enc : Encoded G S v g f p) {a : Slot} (i : a ∈ slots g (ws.map p)) :
    degree g (ws.map p) a = (neighborsIn G S (value v f ws a)).card ∧
    total g (ws.map p) a = rowsum G S (value v f ws a) := by
  let F := value v f ws
  have inj : Set.InjOn F ↑(slots g (ws.map p)) :=
    fun _ j _ l eq => injective r nd allW (p := p) (legal.mp j) (legal.mp l) eq
  have localInj (b : Slot) : Set.InjOn F ↑(neighborhood g (ws.map p) b) :=
    inj.mono (show neighborhood g (ws.map p) b ⊆ slots g (ws.map p) from filter_subset _ _)
  have image_eq (b) (j : b ∈ slots g (ws.map p)) :
      (neighborhood g (ws.map p) b).image F = neighborsIn G S (F b) := by
    rw [neighborsIn,← full m r allW p,filter_image]
    apply congrArg (fun T : Finset Slot => T.image F)
    exact filter_congr fun _ l => link_correct h m r allW enc (legal.mp j) (legal.mp l)
  have eq (b) (j : b ∈ slots g (ws.map p)) :
      degree g (ws.map p) b = (neighborsIn G S (F b)).card := by
    rw [degree,← image_eq b j,card_image_of_injOn (localInj b)]
  refine ⟨eq a i,?_⟩
  change _ = ∑ y ∈ neighborsIn G S (F a), (neighborsIn G S y).card
  rw [← image_eq a i,sum_image (localInj a)]
  exact sum_congr rfl fun b j => eq b (mem_filter.mp j).1

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Slots99
