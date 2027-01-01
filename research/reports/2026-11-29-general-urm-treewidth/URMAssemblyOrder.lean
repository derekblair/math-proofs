import URMAssemblyTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMTreewidth URMUnrank Finset Routing
variable {V : Type} [LinearOrder V]

def edgeKey : Sym2 V → V ×ₗ V :=
  Sym2.lift ⟨fun x y => toLex (min x y,max x y),
    fun x y => by dsimp only; rw [min_comm,max_comm]⟩

theorem edgeKey_pair (e : Sym2 V) :
    s((ofLex (edgeKey e)).1,(ofLex (edgeKey e)).2) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    change s(min x y,max x y) = s(x,y)
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,Sym2.eq_swap]

theorem edgeKey_injective : Function.Injective (edgeKey (V := V)) := by
  intro e f h
  exact (edgeKey_pair e).symm.trans
    ((congrArg (fun p : V ×ₗ V => s((ofLex p).1,(ofLex p).2)) h).trans (edgeKey_pair f))

/-- Local lexicographic order on the two sorted endpoints. No order
instance on unordered edges is required from the caller. -/
def numbering (E : Finset (Sym2 V)) : Fin E.card ≃ ↥E :=
  letI : LinearOrder (Sym2 V) := LinearOrder.lift' edgeKey edgeKey_injective
  (E.orderIsoOfFin rfl).toEquiv

theorem positions (E : Finset (Sym2 V)) (f : Fin E.card ≃ ↥E) :
    (names f (List.finRange E.card)).toFinset = E := by
  ext e
  rw [List.mem_toFinset,names,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (f i).property
  · intro he
    obtain ⟨i,hi⟩ := f.surjective ⟨e,he⟩
    exact ⟨i,by simp,congrArg Subtype.val hi⟩

/-- A mask outside the input bank can require a nonedge. Detect this
before dropping the unnumbered positions. -/
def checked (E : Finset (Sym2 V)) (a : Input V) {n : ℕ} (z : Packet n E.card) :
    Cell n E.card :=
  if a.required ⊆ E then
    (evalBits n E.card z.steps z.bits (inputBits (numbering E) a n)).value
  else ⟨false,loadValue n (0,0)⟩

variable [Fintype V] {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}

theorem missing_required (h : td.RootValid G t) (a : Input V)
    (bad : ¬ a.required ⊆ td.introEdges) (w : ℤ) : ¬ (uniqueAt G a w).Nonempty := by
  rintro ⟨M,hm⟩
  simp only [uniqueAt,candidatesAt,fiber,mem_filter] at hm
  have req : a.required ⊆ M := hm.1.2.1
  have good : IsMatching G M := hm.2.1
  apply bad
  intro e he
  change e ∈ (↑td.introEdges : Set (Sym2 V))
  rw [h.2.2]
  exact good.1 e (req he)

/-- No numbering, decision order or required-edge premise is needed.
The index maps below use the entire numbered range once. -/
theorem checked_spec (h : td.RootValid G t) (B : ℕ) (a : Input V)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let f := numbering E
    let z := generate t B td f
    let y := checked E a z
    (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    (y.live = true →
      let w := score n y.data.objective
      (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) ∧
      ∀ (k : Option ℕ) (Q D : Finset (Sym2 V)), Q ⊆ E → D ⊆ E →
        let u := indexing n m z.steps z.bits (inputBits f a n)
          (sizeBits m k) (List.finRange m) (flags f Q) (flags f D)
        InverseOn f u (fiber (bySize (uniqueAt G a w) k) Q D)) := by
  intro E m n f z y
  unfold y
  by_cases sub : a.required ⊆ E
  · have req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [← h.2.2]
      exact fun _ he => sub he
    obtain ⟨no,yes⟩ := generate_spec h B f a req hw
    rw [checked,if_pos sub]
    refine ⟨no,fun live => ?_⟩
    obtain ⟨feas,top,fields,maps⟩ := yes live
    refine ⟨feas,top,fields,fun k Q D hQ hD => maps k (List.finRange m) Q D hQ ?_⟩
    rw [positions E f]
    exact hD.trans subset_union_right
  · rw [checked,if_neg sub]
    exact ⟨⟨fun _ => missing_required h a sub,fun _ => rfl⟩,
      fun live => (Bool.false_ne_true live).elim⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.edgeKey_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.edgeKey_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.positions
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.missing_required
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.checked_spec
