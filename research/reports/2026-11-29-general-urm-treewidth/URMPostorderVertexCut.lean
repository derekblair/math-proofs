import URMPostorderFlow

/-!
A split network for the two surviving terminal classes. Vertex names are
arbitrary naturals. Only adjacency within the supplied vertex list matters.
A certificate records the deleted vertices and a side for each survivor.
-/
namespace URMSeparator.VertexCut

structure Valid (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat)
    (D : List Nat) (p : Nat → Bool) : Prop where
  nodup : D.Nodup
  sub : D ⊆ U
  size : D.length ≤ r
  left : ∀ x ∈ A, x ∉ D ∧ p x = true
  right : ∀ x ∈ C, x ∉ D ∧ p x = false
  agree : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → x ∉ D → y ∉ D → p x = p y

inductive Node where
  | source | sink | input (v : Nat) | output (v : Nat)
  deriving DecidableEq

open Node

def bridge (v : Nat) : Node × Node := (input v, output v)

def free (U A C : List Nat) :=
  U.filter fun v => decide (v ∉ A ∧ v ∉ C)

def links (adj : Nat → Nat → Bool) (U : List Nat) : List (Node × Node) :=
  U.flatMap fun x =>
    (U.filter fun y => adj x y || adj y x).map fun y => (output x, input y)

/-- An edge in either orientation produces links in both directions. -/
def protectedArcs (adj : Nat → Nat → Bool) (U A C : List Nat) : List (Node × Node) :=
  A.map (fun x => (source, input x)) ++
    (C.map (fun x => (output x, sink)) ++
      ((U.filter fun x => decide (x ∈ A ∨ x ∈ C)).map bridge ++ links adj U))

/-- Represent capacity r+1 by parallel copies, with one copy of each free bridge. -/
def network (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat) :=
  (free U A C).map bridge ++
    (protectedArcs adj U A C).flatMap fun e => List.replicate (r+1) e

def deleted (U A C : List Nat) (q : Node → Bool) :=
  (free U A C).filter fun v => q (input v) && !(q (output v))

def search (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat) :
    Option (List Nat × (Nat → Bool)) :=
  (Flow.decideCut (network adj U A C r) source sink r).map fun xs =>
    let q := fun v => decide (v ∈ xs)
    (deleted U A C q, fun v => q (input v))

private theorem copies (es : List (Node × Node)) (n : Nat) (q : Node → Bool) :
    Flow.capacity (es.flatMap fun e => List.replicate n e) q = n * Flow.capacity es q := by
  unfold Flow.capacity
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      List.filter_replicate, List.filter_cons]
    split <;> simp [Nat.mul_add, Nat.add_comm]

theorem charge (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat) (q : Node → Bool) :
    Flow.capacity (network adj U A C r) q =
      (deleted U A C q).length + (r+1) * Flow.capacity (protectedArcs adj U A C) q := by
  rw [← copies, network]
  simp only [Flow.capacity, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  rfl

variable {adj : Nat → Nat → Bool} {U A C D : List Nat} {r x y : Nat}
  {p : Nat → Bool} {q : Node → Bool}

private theorem link (hx : x ∈ U) (hy : y ∈ U) (h : adj x y = true ∨ adj y x = true) :
    (output x, input y) ∈ protectedArcs adj U A C :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨hy, (Bool.or_eq_true ..).mpr h⟩, rfl⟩⟩)))

private theorem terminal (hx : x ∈ U) (h : x ∈ A ∨ x ∈ C) :
    (input x, output x) ∈ protectedArcs adj U A C :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true h⟩, rfl⟩)))

private theorem deleted_iff :
    x ∈ deleted U A C q ↔
      (x ∈ U ∧ x ∉ A ∧ x ∉ C) ∧ q (input x) = true ∧ q (output x) = false := by
  simp only [deleted, free, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']

private theorem decode (hu : U.Nodup) (ha : A ⊆ U) (hc : C ⊆ U)
    (hs : q source = true) (ht : q sink = false)
    (bound : Flow.capacity (network adj U A C r) q ≤ r) :
    Valid adj U A C r (deleted U A C q) (fun v => q (input v)) := by
  rw [charge] at bound
  have closed : ∀ a b, (a,b) ∈ protectedArcs adj U A C → q a = true → q b = true := by
    intro a b he h
    by_cases hb : q b = true
    · exact hb
    have hp : 0 < Flow.capacity (protectedArcs adj U A C) q :=
      List.length_filter_pos_iff.mpr ⟨(a,b), he, by simp [h, hb]⟩
    have := Nat.le_mul_of_pos_right (r+1) hp
    omega
  have pass : ∀ v ∈ U, v ∉ deleted U A C q → q (input v) = true → q (output v) = true := by
    intro v hv live hi
    by_cases h : v ∈ A ∨ v ∈ C
    · exact closed _ _ (terminal hv h) hi
    by_cases ho : q (output v) = true
    · exact ho
    exact False.elim (live (deleted_iff.mpr ⟨⟨hv, fun a => h (.inl a), fun c => h (.inr c)⟩,
      hi, Bool.eq_false_iff.mpr ho⟩))
  refine ⟨List.filter_sublist.nodup (List.filter_sublist.nodup hu),
    fun _ h => (deleted_iff.mp h).1.1, by omega, ?_, ?_, ?_⟩
  · intro v hv
    have hi := closed source (input v) (List.mem_append_left _
      (List.mem_map.mpr ⟨v, hv, rfl⟩)) hs
    have ho := closed _ _ (terminal (ha hv) (.inl hv)) hi
    exact ⟨fun h => Bool.noConfusion (ho.symm.trans (deleted_iff.mp h).2.2), hi⟩
  · intro v hv
    refine ⟨fun h => (deleted_iff.mp h).1.2.2 hv, Bool.eq_false_iff.mpr ?_⟩
    intro hi
    have ho := closed _ _ (terminal (hc hv) (.inr hv)) hi
    have bad := closed (output v) sink (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨v, hv, rfl⟩))) ho
    exact Bool.noConfusion (bad.symm.trans ht)
  · intro v hv w hw h vw ww
    exact Bool.eq_iff_iff.mpr
      ⟨fun hi => closed _ _ (link hv hw (.inl h)) (pass v hv vw hi),
       fun hi => closed _ _ (link hw hv (.inr h)) (pass w hw ww hi)⟩

theorem found (hu : U.Nodup) (ha : A ⊆ U) (hc : C ⊆ U)
    (h : search adj U A C r = some (D,p)) : Valid adj U A C r D p := by
  obtain ⟨xs, hxs, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hs, ht, bound⟩ := Flow.found hxs
  cases eq
  exact decode hu ha hc (decide_eq_true hs) (decide_eq_false ht) bound

/-- Put deleted inputs on the source side and deleted outputs on the sink
side. In either direction an incident link then contributes nothing. -/
def encode (D : List Nat) (p : Nat → Bool) : Node → Bool
  | source => true
  | sink => false
  | input x => decide (x ∈ D) || p x
  | output x => decide (x ∉ D) && p x

private theorem no_cross (v : Valid adj U A C r D p) :
    Flow.capacity (protectedArcs adj U A C) (encode D p) = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro e he
  simp only [protectedArcs, links, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Bool.or_eq_true] at he
  rcases he with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,⟨_,hx⟩,rfl⟩ |
    ⟨x,hx,y,⟨hy,h⟩,rfl⟩
  · simp [encode, (v.left x hx).2]
  · simp [encode, (v.right x hx).2]
  · have live : x ∉ D := hx.elim (fun a => (v.left x a).1) (fun c => (v.right x c).1)
    simp [encode, bridge, live]
  · by_cases a : x ∈ D
    · simp [encode, a]
    by_cases b : y ∈ D
    · simp [encode, b]
    have eq := h.elim (fun h => v.agree x hx y hy h a b)
      (fun h => (v.agree y hy x hx h b a).symm)
    simp [encode, a, b, eq]

theorem encode_cost (hu : U.Nodup) (v : Valid adj U A C r D p) (budget : Nat) :
    Flow.capacity (network adj U A C budget) (encode D p) = D.length := by
  rw [charge, no_cross v, Nat.mul_zero, Nat.add_zero]
  have hn : (deleted U A C (encode D p)).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup hu)
  refine Nat.le_antisymm (hn.length_le_of_subset ?_) (v.nodup.length_le_of_subset ?_)
  · intro x hx
    by_cases h : x ∈ D
    · exact h
    have ⟨_,a,b⟩ := deleted_iff.mp hx
    simp [encode, h] at a b
    exact Bool.noConfusion (a.symm.trans b)
  intro x hx
  refine deleted_iff.mpr ⟨⟨v.sub hx, fun a => (v.left x a).1 hx, fun c => (v.right x c).1 hx⟩, ?_⟩
  simp [encode, hx]

theorem failed (hu : U.Nodup) (h : search adj U A C r = none)
    (v : Valid adj U A C r D p) : False := by
  have over := Flow.failed (Option.map_eq_none_iff.mp h) (encode D p) rfl rfl
  rw [encode_cost hu v] at over
  exact Nat.not_lt_of_ge v.size over

/-- Minimality for this prescribed split, including comparisons against
certificates whose size bound differs from the search budget. -/
theorem minimum (hu : U.Nodup) (h : search adj U A C r = some (D,p))
    {r' : Nat} {D' : List Nat} {p' : Nat → Bool} (v : Valid adj U A C r' D' p') :
    D.length ≤ D'.length := by
  obtain ⟨xs, hxs, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have bound := (Flow.minimum hxs).2.2.2 (encode D' p') rfl rfl
  rw [encode_cost hu v, charge] at bound
  exact Nat.le_trans (Nat.le_add_right _ _) bound

theorem success_iff (hu : U.Nodup) (ha : A ⊆ U) (hc : C ⊆ U) :
    (search adj U A C r).isSome = true ↔ ∃ D p, Valid adj U A C r D p := by
  cases h : search adj U A C r with
  | none =>
    exact ⟨fun b => Bool.noConfusion b, fun ⟨_, _, v⟩ => False.elim (failed hu h v)⟩
  | some dp =>
    obtain ⟨D,p⟩ := dp
    exact ⟨fun _ => ⟨D,p,found hu ha hc h⟩, fun _ => rfl⟩

end URMSeparator.VertexCut

#print axioms URMSeparator.VertexCut.network
#print axioms URMSeparator.VertexCut.search
#print axioms URMSeparator.VertexCut.charge
#print axioms URMSeparator.VertexCut.found
#print axioms URMSeparator.VertexCut.encode_cost
#print axioms URMSeparator.VertexCut.failed
#print axioms URMSeparator.VertexCut.minimum
#print axioms URMSeparator.VertexCut.success_iff
