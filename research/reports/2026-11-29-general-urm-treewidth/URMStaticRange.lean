import URMStaticPlan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice URMTreewidth
variable {K V : Type} {m t W U : ℕ} {a : Input V}

def Fits (a : Input V) (W : ℕ) (xs : Blocks K V m) :=
  ∀ p ∈ xs, allowance a p.2 ≤ W

theorem split_expand {xs : Blocks K V m} {g : K → Blocks K V m} {p : K × Term V m}
    (hp : p ∈ expand xs g) :
    ∃ x ∈ xs, ∃ y ∈ g x.1, (y.1,Term.mul x.2 y.2) = p := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  exact ⟨x,hx,List.mem_map.mp h⟩

theorem fits_expand {xs : Blocks K V m} {g : K → Blocks K V m}
    (h : Fits a W xs) (step : ∀ k, Fits a U (g k)) : Fits a (W+U) (expand xs g) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := split_expand hp
  exact Nat.add_le_add (h x hx) (step x.1 y hy)

theorem fits_literals (xs : Rows K (Word m)) (h : ∀ p ∈ xs, p.2.1 = 0) :
    Fits a 0 (literals xs) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change q.2.1.natAbs ≤ 0
  simp [h q hq]

theorem fits_edge {b : ℕ} (e : Sym2 V) (x y : Fin b) (u : State b) :
    Fits a (a.weight e).natAbs (edgeRows m e x y u) := by
  intro p hp
  rcases List.mem_append.mp hp with l|r
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp l
    exact Nat.zero_le _
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp r
    exact le_rfl

section Keys
variable [DecidableEq K]

theorem fits_place (k : K) {x : Term V m} (hx : allowance a x ≤ W)
    {xs : Blocks K V m} (h : Fits a W xs) : Fits a W (place k x xs) := by
  induction xs with
  | nil =>
    intro p hp
    rw [place,List.mem_singleton] at hp
    subst p
    exact hx
  | cons q qs ih =>
    obtain ⟨j,y⟩ := q
    have hy : allowance a y ≤ W := h (j,y) (by simp)
    have tail : Fits a W qs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    intro p hp
    rw [place] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl|hp
      · exact max_le hx hy
      · exact tail p hp
    · rcases List.mem_cons.mp hp with rfl|hp
      · exact hy
      · exact ih tail p hp

theorem fits_group {xs : Blocks K V m} (h : Fits a W xs) : Fits a W (groupRows xs) := by
  induction xs with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    rw [groupRows]
    exact fits_place (x := x) k (h (k,x) (by simp)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem fits_fetch (k : K) {xs : Blocks K V m} (h : Fits a W xs) :
    allowance a (fetch k xs) ≤ W := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    rw [fetch]
    split
    · exact h (j,x) (by simp)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

end Keys

variable [LinearOrder V]

/-- The allowance covers the whole unrestricted network, with the
same root width on both sides of a join and at its inner product. -/
theorem network_fits (a : Input V) (td : NiceTD V) (f : V → Fin (t+1)) :
    Fits a (total Storage.price (schedule a td f)) (network m td f) := by
  induction td generalizing f with
  | leaf =>
    rw [network,schedule,total]
    apply fits_group
    exact fits_literals _ (by simp)
  | introV v c ih =>
    rw [network,schedule,total]
    apply fits_group
    refine fits_expand (U := 0) (ih f) ?_
    intro u
    exact fits_literals _ (fun _ hp => (intro_contribution (f v) u hp).score)
  | forgetV v c ih =>
    rw [network,schedule,total]
    apply fits_group
    let g := restore (c.bag.erase v) f v
    refine fits_expand (U := 0) (ih g) ?_
    intro u
    exact fits_literals _ (fun _ hp => (drop_contribution (g v) u hp).score)
  | introE u v c ih =>
    rw [network,schedule,total]
    exact fits_group (fits_expand (ih f) (fits_edge s(u,v) (f u) (f v)))
  | join l r il ir =>
    rw [network,schedule,total,add_assoc]
    apply fits_group
    refine fits_expand (il f) ?_
    intro u
    refine fits_expand (U := 0) (ir f) ?_
    intro v
    exact fits_literals _ (fun _ hp => (join_contribution u v hp).2.score)

theorem network_result [Fintype V] {G : SimpleGraph V} {td : NiceTD V} (a : Input V)
    (h : td.SubtreeValid G t) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    readCell (run (ports a n) (output t td)) = packed a t td := by
  intro n
  refine (run_spec a _ ?_).trans (output_eval a t td)
  unfold output
  exact (fits_fetch (key (initial (t+1))) (network_fits (m := td.introEdges.card) a td
    (fun _ => (0 : Fin (t+1))))).trans_lt (Storage.price_bound a h (fun _ => 0) B hw)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.split_expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_literals
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_place
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fits_fetch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.network_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.network_result
