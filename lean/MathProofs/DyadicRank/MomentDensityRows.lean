import MathProofs.DyadicRank.MomentDensityCount

/-! A certificate using only the neighbours of each vertex on
the proposed first side. The rest of the graph is unrestricted. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentDuo (batchSize)
open MomentIsland (Closed)
open MomentTicket (incoming)
open MomentFusion (plan)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (sources)
variable {n d : ℕ} {N : Input n} {f : Colour n} {a : Fin n}

theorem local_bound (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hr : (MomentTrace.rows N (N a).toFinset univ).card ≤ d) :
    batchSize N a ≤ 3*d*degree N a := by
  have hm (x : Fin n) (hx : x ∈ N a) : (N x).toFinset ∈ MomentTrace.rows N (N a).toFinset univ :=
    mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,by rw [inter_univ]⟩
  obtain ⟨hl,ht⟩ := MomentTicket.mixed_counts (D := fun _ => false) hu hn
    (MomentTwin.canonical_valid N) a
  have hi : (incoming (plan N) N a).card ≤ d :=
    hl.trans ((MomentTicket.incoming_le (N := N) (a := a)
      (fun x hx => hm x ((hu x a).mp hx))).trans hr)
  have ho : (MomentTicket.outgoing (plan N) N a).card ≤ d := by
    refine ht.trans ((MomentTicket.outgoing_le (N := N) (a := a) ?_).trans hr)
    intro y hy
    rw [hu.column]
    exact hm y hy
  have hx : (incoming (plan N) N a).card ≤ (sources N a).card := card_image_le
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx ho)
    (Nat.mul_le_mul_left (sources N a).card ho)) (Nat.mul_le_mul_left (degree N a) hi)).trans_eq ?_
  rw [hu.column,degree]
  ring

theorem pointwise (hc : Closed N f)
    (h : ∀ x, f x = false → batchSize N x ≤ 3*d*degree N x) : Eligible N d f := by
  refine ⟨hc,fun i hi => ?_⟩
  unfold arcs tickets MomentScatter.total
  rw [mul_sum]
  refine sum_le_sum fun x hx => h x ?_
  rw [← MomentLink.respects hc x,(mem_filter.mp hx).2,hi]

theorem light (hu : Undirected N) (hn : ∀ x, x ∉ N x) (hc : Closed N f)
    (hr : ∀ x, f x = false → (MomentTrace.rows N (N x).toFinset univ).card ≤ d) : Eligible N d f :=
  pointwise hc (fun x hx => local_bound hu hn (hr x hx))

theorem blocks (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hf : MomentPeel.Eligible N f) : Eligible N 1 f := by
  apply light hu hn hf.1
  intro x hx
  refine card_le_one.mpr ?_
  intro X hX Y hY
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hX
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hY
  rw [inter_univ,inter_univ]
  exact MomentPeel.uniform_of_block hu hf hx a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)

end DyadicRank.MomentDensity
