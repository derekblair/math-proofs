import MathProofs.Sheehan.EightCutCensus.Frame

/-!
# Checking path covers in the cyclic frame

Every witness supplies walks with labelled ends. We separately check all
vertex deficits, including at singleton paths. The soundness lemma uses
the actual edge labels of the shore and the library's path-cover predicate.
-/

namespace Sheehan.EightCutCensus

open Finset Multigraph EightCutParity FourCut
open scoped Classical

def has (F : List Edge) (a b : Nat) : Bool :=
  F.contains (a,b) || F.contains (b,a)

def goes (F : List Edge) (b : Nat) : Nat → List Nat → Bool
  | a, [] => a == b
  | a, z :: zs => has F a z && goes F b z zs

abbrev Leg (k : Nat) := Fin k × List Nat

def walks (n : Nat) (F : List Edge) {k : Nat} (p : Fin k → Nat)
    (μ : PerfMatch k) (W : List (Leg k)) : Bool :=
  W.all (fun w => goes F (p (μ.mate w.1)) (p w.1) w.2) &&
  (decide (∀ i, p i < n ∧ W.any (fun w => w.1 == i || μ.mate w.1 == i) = true)) &&
  (List.range n).all fun x =>
    degree F x + portMult p x == 2 && W.any fun w => p w.1 == x || w.2.contains x

def stepEdges : Nat → List Nat → List Edge
  | _, [] => []
  | a, b :: t => (min a b, max a b) :: stepEdges b t

def walkEdges {k : Nat} (p : Fin k → Nat) (W : List (Leg k)) : List Edge :=
  W.flatMap fun w => stepEdges (p w.1) w.2

def two (n : Nat) (F : List Edge) (p : Fin 4 → Nat) (W : List (Leg 4)) : Bool :=
  let T := walkEdges p W
  simple n T && T.all (fun e => rim n e.1 e.2 || has F e.1 e.2) && walks n T p matchI W

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {S T : Finset E} {n : Nat} {F : List Edge} {v : Nat → V}

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma goes_sound (ht : Represents G T v F) {a b : Nat} {xs : List Nat}
    (hw : goes F b a xs = true) :
    (G.toSimpleGraph T).Reachable (v a) (v b) ∧
      ∀ x ∈ xs, (G.toSimpleGraph T).Reachable (v a) (v x) := by
  induction xs generalizing a with
  | nil =>
    simp only [goes, beq_iff_eq] at hw
    subst a
    exact ⟨.refl _, by simp⟩
  | cons z zs ih =>
    simp only [goes, Bool.and_eq_true, has, Bool.or_eq_true, List.contains_iff_mem] at hw
    have haz := (ht.adj hw.1).reachable
    obtain ⟨hb,hrest⟩ := ih hw.2
    refine ⟨haz.trans hb, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact haz
    · exact haz.trans (hrest _ hx)

omit [Fintype V] in
lemma Frame.cover (h : Frame G S n v) (hi : Function.Injective G.ends)
    (ht : Represents G T v F) (hf : simple n F = true)
    {m : Nat} {p : Fin (2*m) → Nat} {μ : PerfMatch (2*m)} {W : List (Leg (2*m))}
    (hw : walks n F p μ W = true) : G.IsPathCover (v ∘ p) μ T := by
  simp only [walks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hw
  obtain ⟨⟨hw, hp⟩, hx⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hxn, rfl⟩ := h.onto y
    have hm : portMult (v ∘ p) (v x) = portMult p x := by
      unfold portMult
      congr 1
      ext i
      simp only [mem_filter, Function.comp_apply, mem_univ, true_and]
      exact ⟨h.inj (hp i).1 hxn, congrArg v⟩
    rw [h.degree_eq hi ht hf hxn, hm]
    exact (hx x (List.mem_range.mpr hxn)).1
  · intro i
    obtain ⟨w, hw', hi'⟩ := (hp i).2
    have hr := (goes_sound ht (hw w hw')).1
    rcases hi' with rfl | rfl
    · exact hr
    · simp only [Function.comp_apply, μ.invol]
      exact hr.symm
  · intro y
    obtain ⟨x, hxn, rfl⟩ := h.onto y
    obtain ⟨w, hw', hmem⟩ := (hx x (List.mem_range.mpr hxn)).2
    refine ⟨w.1, ?_⟩
    rcases hmem with rfl | hmem
    · exact .refl _
    · exact ((goes_sound ht (hw w hw')).2 x hmem).symm

omit [Fintype V] in
theorem realize (h : Frame G S n v) (hi : Function.Injective G.ends)
    (ht : Represents G S v F) {T : List Edge} (hf : simple n T = true)
    (he : ∀ e ∈ T, rim n e.1 e.2 = true ∨ has F e.1 e.2 = true) :
    ∃ U, Represents G U v T := by
  have ha (t : Edge) (hmem : t ∈ T) : ∃ e, G.ends e = edgeAt v t := by
    obtain ⟨hab,hb⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).1 _ hmem)
    rcases he _ hmem with hr | hr
    · obtain ⟨e, _, he'⟩ := h.blue (hab.trans hb) hb hr
      exact ⟨e,he'⟩
    · simp only [has, Bool.or_eq_true, List.contains_iff_mem] at hr
      obtain ⟨e, _, he'⟩ := ht.adj hr
      exact ⟨e,he'⟩
  exact represents_of_edges hi ha

omit [Fintype V] in
theorem two_sound (h : Frame G S n v) (hi : Function.Injective G.ends)
    (ht : Represents G S v F) {p : Fin 4 → Nat} {W : List (Leg 4)}
    (hw : two n F p W = true) : ∃ U, G.IsPathCover (m := 2) (v ∘ p) matchI U := by
  simp only [two, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hw
  obtain ⟨⟨hf,he⟩, hw⟩ := hw
  obtain ⟨U,hU⟩ := realize h hi ht hf he
  exact ⟨U,h.cover hi hU hf hw⟩

omit [Fintype E] in
/-- Matching the endpoint multiplicities gives a bijection of labels.
Reachability in the fixed red cover forces this bijection to preserve pairs. -/
theorem align {p q : Fin 8 → V}
    (hp : G.IsPathCover (m := 4) p P_canon8 S)
    (hq : G.IsPathCover (m := 4) q P_canon8 S) :
    ∃ σ : Equiv.Perm (Fin 8), (∀ i, p (σ i) = q i) ∧ P_canon8.permute σ = P_canon8 := by
  have hc (x : V) : Fintype.card {i // q i = x} = Fintype.card {i // p i = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.add_left_cancel ((hq.1 x).trans (hp.1 x).symm)
  let e (x : V) := Fintype.equivOfCardEq (hc x)
  let σ := Equiv.ofFiberEquiv e
  have eq (i) : p (σ i) = q i := Equiv.ofFiberEquiv_map e i
  refine ⟨σ,eq,PerfMatch.ext ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  simp only [PerfMatch.permute, Equiv.symm_apply_apply]
  have hr := hq.2.1 j
  rw [← eq, ← eq (P_canon8.mate j)] at hr
  exact ((hp.reachable_ports_iff _ _).mp hr).resolve_left
    (σ.injective.ne (P_canon8.ne_self j))

end Sheehan.EightCutCensus
