import URMLevelPoints

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

def Frame (M : Finset (Sym2 V)) (td : NiceTD V) (f : V → Fin (t+1))
    (x : Point (t+1)) (p : Ranks V) :=
  ∃ φ, Rep M td f x.1.state.2.2 p φ ∧
    mask ((Graph.ground M td).image p) (readRanks x.1.state.2.2 φ) = x.2

theorem shift_reads {b n m : ℕ} (s : Row b n m) (φ α : ℚ ↪o ℚ) :
    (readRanks s φ).image α = readRanks s (φ.trans α) := by
  rw [readRanks,image_image] <;> rfl

theorem Frame.relabel (fr : Frame M td f x p) (h : td.SubtreeValid G t)
    (fit : InjectiveOnBag td.bag f) (s : Same (Graph.ground M td) p q) : Frame M td f x q := by
  obtain ⟨φ,rep,bits⟩ := fr
  obtain ⟨α,eq⟩ := s.move
  refine ⟨φ.trans α,(rep.shift fit α).replace h (fun i hi => (eq i hi).symm),?_⟩
  rw [← moved_image α eq,← shift_reads,mask_image _ _ α.strictMono,bits]

/-- Choose coordinates for a full weave, then recover the code scale
from the two sets of visible coordinates. Neither set need be nonempty. -/
theorem place {A B D E : Finset ℚ} {L R : Finset ℕ} {a b : Profile} {w : Weft}
    (d : D ⊆ A) (e : E ⊆ B) (ha : mask A D = a) (hb : mask B E = b)
    (hw : w ∈ weave a b) (test : seen w = pattern L R) :
    ∃ α β θ : ℚ ↪o ℚ, L.image (scale θ) = D.image α ∧ R.image (scale θ) = E.image β ∧
      route (A.image α) (B.image β) = w.map direction ∧
      mask (A.image α ∪ B.image β) ((L ∪ R).image (scale θ)) = bits w := by
  subst a b
  obtain ⟨α,β,shape⟩ := realize_route hw
  have eq := recover hw (mask_image A D α.strictMono) (mask_image B E β.strictMono) shape
  obtain ⟨marks,path⟩ := mix_marks (show D.image α ⊆ A.image α from image_subset_image d)
    (show E.image β ⊆ B.image β from image_subset_image e)
  rw [eq] at marks path
  obtain ⟨θ,l,r⟩ := route_code (test.symm.trans path)
  exact ⟨α,β,θ,l,r,shape,by rw [image_union,l,r,marks]⟩

theorem read_route {A B D E : Finset ℚ} {L R : Finset ℕ} {a b : Profile}
    (d : D ⊆ A) (e : E ⊆ B) (ha : mask A D = a) (hb : mask B E = b)
    (θ : ℚ ↪o ℚ) (left : L.image (scale θ) = D) (right : R.image (scale θ) = E) :
    ∃ w ∈ weave a b, seen w = pattern L R ∧ route A B = w.map direction := by
  subst a b
  refine ⟨mix A B D E,mix_mem ..,(mix_marks d e).2.trans ?_,(mix_route ..).symm⟩
  rw [← left,← right]
  exact route_image L R (scale_mono θ)

theorem single_mask (i : ℚ) : mask {i} {i} = [true] := by simp [mask,asc]

theorem same_single (u : V) (p q : Ranks V) : Same {u} p q := by
  simp [Same]

theorem ground_add (M : Finset (Sym2 V)) (td : NiceTD V) (hit : u ∈ satVerts M) :
    Graph.ground M (.introV u td) = Graph.ground M td ∪ {u} := by
  ext i
  simp only [Graph.ground,NiceTD.allVerts,mem_inter,mem_insert,mem_union,mem_singleton]
  by_cases e : i = u
  · simp [e,hit]
  · simp [e]

theorem ground_off (M : Finset (Sym2 V)) (td : NiceTD V) (miss : u ∉ satVerts M) :
    Graph.ground M (.introV u td) = Graph.ground M td := by
  ext i
  simp only [Graph.ground,NiceTD.allVerts,mem_inter,mem_insert]
  by_cases e : i = u
  · simp [e,miss]
  · simp [e]

theorem ground_join (M : Finset (Sym2 V)) (l r : NiceTD V) :
    Graph.ground M (.join l r) = Graph.ground M l ∪ Graph.ground M r := by
  ext i
  simp only [Graph.ground,NiceTD.allVerts,mem_inter,mem_union]
  tauto

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.shift_reads
#print axioms URMForestLift.Reduction.Cut.Census.Frame.relabel
#print axioms URMForestLift.Reduction.Cut.Census.place
#print axioms URMForestLift.Reduction.Cut.Census.read_route
#print axioms URMForestLift.Reduction.Cut.Census.single_mask
#print axioms URMForestLift.Reduction.Cut.Census.same_single
#print axioms URMForestLift.Reduction.Cut.Census.ground_add
#print axioms URMForestLift.Reduction.Cut.Census.ground_off
#print axioms URMForestLift.Reduction.Cut.Census.ground_join
