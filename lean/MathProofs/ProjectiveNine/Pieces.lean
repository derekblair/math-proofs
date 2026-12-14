import MathProofs.ProjectiveNine.Interval

namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V]

/-- The topological input is a finite polygonal map, given by its
vertex-face incidence relation. Euler characteristic one for a cubic
map is written without fractions. -/
structure Projective (M : Frame F V) [Fintype F] [Fintype V] : Prop where
  cellular : M.Cellular
  euler : Fintype.card V + 2 = 2 * Fintype.card F

namespace Frame
variable (M : Frame F V)

def Outside (x : V) : Prop := ∀ f, x ∈ M.rim f → (M.rim f).card ≠ 3

noncomputable def unmarked [Fintype V] : Finset V := by
  classical
  exact univ.filter M.Outside

theorem square {a b c d : V} (ab : M.Adj a b) (bc : M.Adj b c)
    (cd : M.Adj c d) (da : M.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : Dyadic M.Adj := by
  have card : ({a,b,c,d} : Finset V).card = 4 := by
    simp [ab.1,ac,da.1.symm,bc.1,bd,cd.1]
  refine ⟨{a,b,c,d},⟨by omega,a,{b,c,d},by simp [ab.1,ac,da.1.symm],rfl,?_⟩,.inl card⟩
  exact .step ab (.step bc (.step cd (.edge da) (by simp)) (by simp [cd.1])) (by simp [bc.1,bd])

/-- Non-triangular faces will survive the contraction. -/
abbrev Kept := {f : F // (M.rim f).card ≠ 3}

def Piece (s : Finset V) : Prop :=
  (∃ x, M.Outside x ∧ s = {x}) ∨ ∃ f, (M.rim f).card = 3 ∧ s = M.rim f

noncomputable instance pieceDec : DecidablePred M.Piece := Classical.decPred _

abbrev Node := {s : Finset V // M.Piece s}

theorem covers (x : V) : ∃ s : M.Node, x ∈ s.val := by
  by_cases e : M.Outside x
  · exact ⟨⟨{x},.inl ⟨x,e,rfl⟩⟩,mem_singleton_self _⟩
  unfold Outside at e
  push Not at e
  obtain ⟨f,h,k⟩ := e
  exact ⟨⟨M.rim f,.inr ⟨f,k,rfl⟩⟩,h⟩

noncomputable def node (x : V) : M.Node := (M.covers x).choose
theorem belongs (x : V) : x ∈ (M.node x).val := (M.covers x).choose_spec

theorem nonempty (s : M.Node) : s.val.Nonempty := by
  rcases s.property with ⟨x,_,e⟩|⟨f,h,e⟩
  · rw [e]; exact singleton_nonempty _
  · exact card_pos.mp (by rw [e,h]; decide)

theorem internal {s : M.Node} {a b : V} (ha : a ∈ s.val) (hb : b ∈ s.val) (n : a ≠ b) :
    ∃ f, (M.rim f).card = 3 ∧ s.val = M.rim f := by
  rcases s.property with ⟨x,_,e⟩|h
  · simp [e] at ha hb; exact (n (ha.trans hb.symm)).elim
  · exact h

theorem inside {s : M.Node} {a b : V} (ha : a ∈ s.val) (hb : b ∈ s.val) (n : a ≠ b) :
    M.Adj a b := by
  obtain ⟨_,h,r⟩ := M.internal ha hb n
  rw [r] at ha hb
  exact M.triangle h ha hb n

end Frame

/-- The contrary assumptions used while constructing the quotient. -/
structure Obstruction (M : Frame F V) : Prop where
  cellular : M.Cellular
  no : ¬ Dyadic M.Adj

namespace Obstruction
variable {M : Frame F V} (o : Obstruction M)
include o

theorem separate {f g x} (h : (M.rim f).card = 3) (k : (M.rim g).card = 3)
    (a : x ∈ M.rim f) (b : x ∈ M.rim g) : f = g := by
  by_contra d
  obtain ⟨y,n,e⟩ := M.meet d a b
  have r := card_union_add_card_inter (M.rim f) (M.rim g)
  rw [e,card_pair n,h,k] at r
  exact o.no ⟨_,M.pairCycle o.cellular d a b,.inl (by omega)⟩

theorem unique {x} {s t : M.Node} (a : x ∈ s.val) (b : x ∈ t.val) : s = t := by
  apply Subtype.ext
  rcases s.property with ⟨y,u,e⟩|⟨f,u,e⟩ <;>
    rcases t.property with ⟨z,w,k⟩|⟨g,w,k⟩ <;> rw [e] at a <;> rw [k] at b <;> rw [e,k]
  · simp at a b; rw [← a,← b]
  · obtain rfl := mem_singleton.mp a; exact (u _ b w).elim
  · obtain rfl := mem_singleton.mp b; exact (w _ a u).elim
  · rw [o.separate u w a b]

theorem mem {x} {s : M.Node} : x ∈ s.val ↔ M.node x = s :=
  ⟨fun h => o.unique (M.belongs _) h,fun h => h ▸ M.belongs x⟩

theorem long (f : M.Kept) : 5 ≤ (M.rim f).card := by
  have a := M.length f
  have b := f.property
  have c : (M.rim f).card ≠ 4 := fun h => o.no ⟨_,M.face o.cellular f,.inl h⟩
  omega

end Obstruction
end ProjectiveNine
