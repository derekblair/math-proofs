import MathProofs.DyadicRank.MomentTicketVolume

/-! A local dictionary needs only the full rows of vertices
incident to the current middle. Its size can be bounded separately
at every middle, even when the global dictionary has linear size. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open MomentRediscover (panel Blocks)
open MomentTrace (VC count_vc bound_le)
open MomentTwin (Undirected canonical canonical_valid canonical_left canonical_right)
open Route (Input)
open Sieve.Pinned (sources)
variable {n r : ℕ} {N : Input n} {a : Fin n} {A : Finset (Finset (Fin n))}

theorem incoming_le (h : ∀ x, a ∈ N x → (N x).toFinset ∈ A) :
    (incoming (panel N) N a).card ≤ A.card := by
  change ((sources N a).image (canonical N).left).card ≤ A.card
  refine card_le_card_of_injOn (fun x => (N x).toFinset) ?_ ?_
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    change (N ((canonical N).left x)).toFinset ∈ A
    rw [← (canonical_valid N).1 x]
    exact h x (mem_filter.mp hx).2
  · intro u hu v hv he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact (canonical_left N x y).mpr (((canonical_valid N).1 x).trans
      (he.trans ((canonical_valid N).1 y).symm))

theorem outgoing_le (h : ∀ y, y ∈ N a → sources N y ∈ A) :
    (outgoing (panel N) N a).card ≤ A.card := by
  change ((N a).toFinset.image (canonical N).right).card ≤ A.card
  refine card_le_card_of_injOn (sources N) ?_ ?_
  · intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    rw [← (canonical_valid N).2 y]
    exact h y (List.mem_toFinset.mp hy)
  · intro u hu v hv he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact (canonical_right N x y).mpr (((canonical_valid N).2 x).trans
      (he.trans ((canonical_valid N).2 y).symm))

theorem rows_cap (hu : Undirected N) (h : ∀ a, (MomentTrace.rows N (N a).toFinset univ).card ≤ r) :
    Cap (panel N) N r := by
  intro a
  have hm (x : Fin n) (hx : x ∈ N a) : (N x).toFinset ∈ MomentTrace.rows N (N a).toFinset univ :=
    mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,by rw [inter_univ]⟩
  refine ⟨(incoming_le (N := N) (a := a) ?_).trans (h a),
    (outgoing_le (N := N) (a := a) ?_).trans (h a)⟩
  · exact fun x hx => hm x ((hu x a).mp hx)
  · intro y hy
    rw [hu.column]
    exact hm y hy

theorem rank_rows (hr : ∀ a, (cut (Sparse.host N) (N a).toFinset univ).rank ≤ r)
    (hv : ∀ a, VC (MomentTrace.rows N (N a).toFinset univ) 1) (a : Fin n) :
    (MomentTrace.rows N (N a).toFinset univ).card ≤ r+1 :=
  ((count_vc N _ _ (hr a) (hv a)).trans (bound_le r 1)).trans_eq (pow_one _)

theorem rank_cap (hu : Undirected N)
    (hr : ∀ a, (cut (Sparse.host N) (N a).toFinset univ).rank ≤ r)
    (hv : ∀ a, VC (MomentTrace.rows N (N a).toFinset univ) 1) :
    Cap (panel N) N (r+1) :=
  rows_cap hu (rank_rows hr hv)

theorem block_rows (hu : Undirected N) (h : Blocks (MomentTrace.rows N univ univ)) (a : Fin n) :
    (MomentTrace.rows N (N a).toFinset univ).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro X hX Y hY
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
  have hm (v : Fin n) (hv : v ∈ (N a).toFinset) : a ∈ (N v).toFinset ∩ univ :=
    mem_inter.mpr ⟨List.mem_toFinset.mpr ((hu a v).mp (List.mem_toFinset.mp hv)),mem_univ _⟩
  exact h _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y))
    a (hm x hx) (hm y hy)

theorem blocks (hu : Undirected N) (h : Blocks (MomentTrace.rows N univ univ)) :
    Cap (panel N) N 1 :=
  rows_cap hu (block_rows hu h)

end DyadicRank.MomentTicket
