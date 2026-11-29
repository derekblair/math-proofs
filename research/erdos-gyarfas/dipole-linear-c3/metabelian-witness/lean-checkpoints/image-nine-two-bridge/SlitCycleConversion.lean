import TwoCommuting

namespace NineAdapter.SlitCycleConversion
open OrderTwoSlit OrderTwoFullSlits OrderTwoRecover SignedSlitRows SlitRealizedProfile TwoCommuting
variable {G : Type} [AddCommGroup G]

private theorem ndFrom {X : Type} (x : X) (l : List X) (h : DistinctFrom x l) : x ∉ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    exact fun hm => (List.mem_cons.mp hm).elim h.1 (ih h.2)

private theorem nd {X : Type} (l : List X) (h : Distinct l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih => exact List.nodup_cons.mpr ⟨ndFrom x xs h.1, ih h.2⟩

private theorem chainOfWalk {E : Node G → Node G → Prop} {p q mid}
    (w : Walk E p mid q) : ((p::mid)++[q]).IsChain E := by
  induction w with
  | edge h => exact List.isChain_cons_cons.mpr ⟨h, by simp⟩
  | step h _ ih => exact List.isChain_cons_cons.mpr ⟨h, ih⟩

private theorem nextOfChain {X : Type} {E : X → X → Prop} {l : List X}
    (h : l.IsChain E) (i : Nat) (hi : i+1<l.length) : E l[i] l[i+1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      obtain ⟨hedge, hrest⟩ := List.isChain_cons_cons.mp h
      cases i with
      | zero => exact hedge
      | succ i => exact ih hrest i (by simpa using hi)

private theorem finCycle {E : Node G → Node G → Prop} {n : Nat}
    (h : CycleIn E n) :
    ∃ p : Fin n → Node G, Function.Injective p ∧ ∀ i : Fin n,
      E (p i) (p ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  obtain ⟨x, mid, rfl, hnd, hwalk⟩ := h
  let l := x::mid
  refine ⟨fun i => l[i.val], ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((nd l hnd).getElem_inj_iff.mp hij)
  · intro i
    have hmod : (i.val+1)%l.length < l.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    have hi : i.val + 1 < (l ++ [x]).length := by
      have hi' : i.val < l.length := i.isLt
      simp [hi']
    have hs := nextOfChain (chainOfWalk hwalk) i.val hi
    change E (l ++ [x])[i.val] (l ++ [x])[i.val+1] at hs
    change E l[i.val] l[(i.val+1)%l.length]
    rw [List.getElem_append_left (h := i.isLt)] at hs
    by_cases hin : i.val+1 < l.length
    · simpa only [Nat.mod_eq_of_lt hin, List.getElem_append_left (h := hin)] using hs
    · have heq : i.val+1 = l.length := by
        have hi' : i.val < l.length := i.isLt
        omega
      rw [List.getElem_append_right (by omega), ] at hs
      have hz : i.val+1-l.length = 0 := by omega
      simp only [hz, List.getElem_cons_zero] at hs
      change E l[i.val] x at hs
      change E l[i.val] l[(i.val+1)%l.length]
      simpa [heq, l] using hs

theorem toDyadic {E : Node G → Node G → Prop} {n : Nat}
    (hn : n=4 ∨ n=8 ∨ n=16) (h : CycleIn E n) :
    MetabelianTape.ExistsDyadicCycle E := by
  obtain rfl | rfl | rfl := hn
  · exact ⟨0, finCycle h⟩
  · exact ⟨1, finCycle h⟩
  · exact ⟨2, finCycle h⟩

theorem mapDyadic {X Y : Type} {E : X → X → Prop} {D : Y → Y → Prop}
    (f : X → Y) (hf : Function.Injective f) (edges : ∀ {p q}, E p q → D (f p) (f q))
    (h : MetabelianTape.ExistsDyadicCycle E) : MetabelianTape.ExistsDyadicCycle D := by
  obtain ⟨k,p,hp,he⟩ := h
  exact ⟨k, fun i => f (p i), fun i j e => hp i j (hf e), fun i => edges (he i)⟩

theorem actualEdge (T : G ≃+ G) (a b : G) {p q}
    (h : adjacency T a b p q) : Edge (affineRev T a) (affineRev T b) p q := by
  obtain ⟨k, hk, rfl⟩ := h
  rcases p with ⟨s,r,x⟩
  have hk' : k=0 ∨ k=1 ∨ k=2 := by have := hk.1; omega
  obtain rfl | rfl | rfl := hk'
  · cases s
    · exact .idEdge r x
    · exact .inv (.idEdge r x)
  · cases r <;> cases s
    · exact .marked0 x
    · simpa [actualStep, affineRev, R, L] using
        Edge.inv (Edge.marked0 (B := affineRev T b) (A := affineRev T a) (T.symm (x-a)))
    · exact .marked1 x
    · simpa [actualStep, affineRev, R, L] using
        Edge.inv (Edge.marked1 (B := affineRev T b) (A := affineRev T a) (T.symm (x-b)))
  · have hs : s=r := hk.2 rfl
    subst r
    cases s
    · exact .cross0 x
    · exact .inv (.cross0 x)

theorem firstDyadic (T U : G ≃+ G) (a b v : G)
    (h : MetabelianTape.ExistsDyadicCycle (adjacency T a b)) :
    MetabelianTape.ExistsDyadicCycle (FullEdge T U a b v) :=
  mapDyadic id (fun _ _ e => e) (fun {_ _} e => first_edges (actualEdge T a b e)) h

def forwardFrame (V : Rev G) : Node G → Node G
  | (s,false,x) => (s,true,V.rev x)
  | (s,true,x) => (s,false,x)

def undoFrame (V : Rev G) : Node G → Node G
  | (s,false,x) => (s,true,x)
  | (s,true,x) => (s,false,V.run x)

theorem frameInjective (V : Rev G) : Function.Injective (forwardFrame V) := by
  apply Function.LeftInverse.injective (g := undoFrame V)
  rintro ⟨s,r,x⟩
  cases r
  · simp [undoFrame, forwardFrame, V.right]
  · rfl

theorem forwardEdges {A B V : Rev G} {p q}
    (h : Edge (conj B V) A p q) :
    EdgeFull A B V (forwardFrame V p) (forwardFrame V q) := by
  induction h with
  | idEdge r x => cases r <;> exact .idEdge _ _
  | marked0 x =>
    have eq : V.rev ((conj B V).run x) = B.run (V.rev x) := V.left _
    simpa only [forwardFrame, L, R, eq] using
      (EdgeFull.marked1 (A := A) (B := B) (V := V) (V.rev x))
  | marked1 x => exact .marked0 x
  | cross0 x =>
    simpa only [forwardFrame, L, R, V.right] using
      (EdgeFull.crossV (A := A) (B := B) (V := V) (V.rev x))
  | inv _ ih => exact .inv ih

theorem secondDyadic (T U : G ≃+ G) (a b v : G)
    (TU : ∀ x, T (U x)=U (T x))
    (h : MetabelianTape.ExistsDyadicCycle (adjacency T (otherTranslation T U b v) a)) :
    MetabelianTape.ExistsDyadicCycle (FullEdge T U a b v) := by
  have heq := OrderTwoPointwise.rev_ext (otherAffine T U b v TU)
  apply mapDyadic (forwardFrame (affineRev U v)) (frameInjective _) _ h
  intro p q hp
  have h0 := actualEdge T (otherTranslation T U b v) a hp
  rw [← heq] at h0
  exact forwardEdges h0

theorem bothCommutingNineDyadic (T U : G ≃+ G) (a b v : G)
    (TU : ∀ x, T (U x)=U (T x))
    (ha : a ∉ image T) (hb : b ∉ image T)
    (equal1 : displacement T a = displacement T b)
    (equal2 : displacement T a = displacement T (otherTranslation T U b v))
    (nine : Nat.card (image T) = 9)
    (derived : ∀ x y, Transports (marked T a b) (switch U v) (false,x) (false,y)) :
    MetabelianTape.ExistsDyadicCycle (FullEdge T U a b v) := by
  obtain ⟨n,hn,h⟩ := bothCommutingNine T U a b v TU ha hb equal1 equal2 nine derived
  exact toDyadic hn h

end NineAdapter.SlitCycleConversion

#print axioms NineAdapter.SlitCycleConversion.firstDyadic
#print axioms NineAdapter.SlitCycleConversion.secondDyadic
#print axioms NineAdapter.SlitCycleConversion.bothCommutingNineDyadic
