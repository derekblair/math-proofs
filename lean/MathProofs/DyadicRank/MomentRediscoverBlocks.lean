import MathProofs.DyadicRank.MomentRediscoverCut

/-! In a disjoint union of complete bipartite blocks, two rows
meeting at a column coincide. No pair of columns can be shattered. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentTrace (VC)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {L T : Finset (Fin n)}

def Blocks (F : Finset (Finset (Fin n))) :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ a ∈ X, a ∈ Y → X = Y

theorem Blocks.vc {F : Finset (Finset (Fin n))} (h : Blocks F) : VC F 1 := by
  intro A ha
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨X,hx,ex⟩ := ha (Subset.refl A)
  obtain ⟨Y,hy,ey⟩ := ha (singleton_subset_iff.mpr hj)
  have hjx : j ∈ A ∩ X := by rw [ex]; exact hj
  have hjy : j ∈ A ∩ Y := by rw [ey]; exact mem_singleton_self _
  have he := h X hx Y hy j (mem_inter.mp hjx).2 (mem_inter.mp hjy).2
  have hix : i ∈ A ∩ X := by rw [ex]; exact hi
  rw [he,ey] at hix
  exact mem_singleton.mp hix

theorem Blocks.transpose (hu : Undirected N) (h : Blocks (MomentTrace.rows N L T)) :
    Blocks (MomentTrace.rows N T L) := by
  intro X hx Y hy a ha hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
  obtain ⟨hax,hal⟩ := mem_inter.mp ha
  obtain ⟨hay,_⟩ := mem_inter.mp hb
  have hxa := (hu x a).mp (List.mem_toFinset.mp hax)
  have hya := (hu y a).mp (List.mem_toFinset.mp hay)
  ext z
  by_cases hz : z ∈ L
  · have he (b : Fin n) (ht : b ∈ T) (hm : b ∈ N a) (hb : z ∈ N b) :
        (N z).toFinset ∩ T = (N a).toFinset ∩ T :=
      h _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hal) b
        (mem_inter.mpr ⟨List.mem_toFinset.mpr ((hu b z).mp hb),ht⟩)
        (mem_inter.mpr ⟨List.mem_toFinset.mpr hm,ht⟩)
    have get (b : Fin n) (ht : b ∈ T) (hm : b ∈ N a)
        (e : (N z).toFinset ∩ T = (N a).toFinset ∩ T) : z ∈ N b := by
      have hm' : b ∈ (N z).toFinset ∩ T := by rw [e]; exact mem_inter.mpr ⟨List.mem_toFinset.mpr hm,ht⟩
      exact (hu b z).mpr (List.mem_toFinset.mp (mem_inter.mp hm').1)
    simp only [mem_inter,hz,and_true,List.mem_toFinset]
    exact ⟨fun h' => get y hy hya (he x hx hxa h'),fun h' => get x hx hxa (he y hy hya h')⟩
  · simp [hz]

end DyadicRank.MomentRediscover
