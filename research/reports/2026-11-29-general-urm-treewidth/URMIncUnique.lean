import URMIncBranch

namespace URMForestLift.Reduction.Incidence
open Finset
variable {U V Y E I W : Type} {F G : Net U W} {B S : U → Prop}
    {g : Tree E V} {f : V → U} {w : E → W} {u v : U} {q : W}

def Supported (F : Net U W) (S : U → Prop) :=
  ∀ a b r, F a b r → S a ∧ S b ∧ a ≠ b

theorem supported (inj : Function.Injective f) : Supported (whole g w f) (names g f) := by
  rintro a b r ⟨i,hi,rfl,h⟩
  have d := inj.ne (distinct g i hi)
  have p : names g f (f (g.ends i).1) := ⟨_,(g.inside i hi).1,rfl⟩
  have z : names g f (f (g.ends i).2) := ⟨_,(g.inside i hi).2,rfl⟩
  rcases h with h|h
  · have e : f (g.ends i).1 = a ∧ f (g.ends i).2 = b := Prod.ext_iff.mp h
    rw [← e.1,← e.2]
    exact ⟨p,z,d⟩
  · have e : f (g.ends i).1 = b ∧ f (g.ends i).2 = a := Prod.ext_iff.mp h
    rw [← e.1,← e.2]
    exact ⟨z,p,d.symm⟩

theorem flip (h : whole g w f u v q) : whole g w f v u q := by
  obtain ⟨i,hi,rfl,h⟩ := h
  rcases h with e|e
  · exact ⟨i,hi,rfl,.inr e⟩
  · exact ⟨i,hi,rfl,.inl e⟩

theorem unique_pair (inj : Function.Injective f) {i j : E}
    (hi : i ∈ g.edges) (hj : j ∈ g.edges)
    (a : Same ((g.ends i).map f f) (u,v))
    (b : Same ((g.ends j).map f f) (u,v)) : i = j := by
  by_contra ne
  apply g.bridge i hi
  have d := direct (p := g.ends) (s := fun e => e ∈ g.edges ∧ e ≠ i) j ⟨hj,ne.symm⟩
  have eq : Same (g.ends i) (g.ends j) := by
    rcases a with a|a <;> rcases b with b|b <;>
      simp only [Prod.map,Prod.swap,Prod.mk.injEq] at a b
    · exact .inl (Prod.ext (inj (a.1.trans b.1.symm)) (inj (a.2.trans b.2.symm)))
    · exact .inr (Prod.ext (inj (a.1.trans b.2.symm)) (inj (a.2.trans b.1.symm)))
    · exact .inr (Prod.ext (inj (a.1.trans b.2.symm)) (inj (a.2.trans b.1.symm)))
    · exact .inl (Prod.ext (inj (a.1.trans b.1.symm)) (inj (a.2.trans b.2.symm)))
  rcases eq with h|h <;> rw [h]
  · exact d
  · exact reversePath d

theorem single_score (inj : Function.Injective f) {r : W}
    (a : whole g w f u v q) (b : whole g w f u v r) : q = r := by
  obtain ⟨i,hi,rfl,ei⟩ := a
  obtain ⟨j,hj,rfl,ej⟩ := b
  exact congrArg w (unique_pair inj hi hj ei ej)

variable [LinearOrder W]

/-- Block the rest of the surviving vertices. A starting edge prevents
separation of its ends at its threshold, so the second forest has an
edge on those same ends with at least that score. -/
theorem detect (agree : Agree F G S) (left : Supported F S) (right : Supported G S)
    (rev : ∀ a b r, G a b r → G b a r) (edge : F u v q) :
    ∃ r, q ≤ r ∧ G u v r := by
  classical
  obtain ⟨hu,hv,ne⟩ := left _ _ _ edge
  let ok := fun z => ¬ S z ∨ z = u ∨ z = v
  let c : Paint U := fun z => if z = u then 1 else 0
  by_contra! miss
  have legal : Legal G ok (q ≤ ·) c := by
    intro a b r e ha hb le
    obtain ⟨sa,sb,_⟩ := right _ _ _ e
    rcases ha.resolve_left (not_not.mpr sa) with rfl|rfl <;>
      rcases hb.resolve_left (not_not.mpr sb) with rfl|rfl
    · rfl
    · exact (miss _ le e).elim
    · exact (miss _ le (rev _ _ _ e)).elim
    · rfl
  have mono : Monotone (q ≤ ·) := fun _ _ a b => le_trans b a
  obtain ⟨d,law,eq⟩ := (agree ok (fun _ h => .inl h) _ mono c).mpr ⟨c,legal,fun _ _ => rfl⟩
  have bad := law _ _ _ edge (.inr (.inl rfl)) (.inr (.inr rfl)) le_rfl
  rw [eq _ hu,eq _ hv] at bad
  simp [c,ne.symm] at bad

variable {h : Tree I Y} {k : Y → U} {z : I → W}

theorem recover (inj : Function.Injective f) (otherInj : Function.Injective k)
    (same : names g f = names h k) (agree : Agree (whole g w f) (whole h z k) (names g f))
    (edge : whole g w f u v q) : whole h z k u v q := by
  have L : Supported (whole g w f) (names g f) := supported inj
  have R : Supported (whole h z k) (names g f) := by rw [same]; exact supported otherInj
  obtain ⟨r,le,a⟩ := detect agree L R (fun _ _ _ => flip) edge
  obtain ⟨s,ge,b⟩ := detect agree.symm R L (fun _ _ _ => flip) a
  have eq := le_antisymm le (ge.trans (single_score inj b edge).le)
  rwa [eq]

def labels (b : Finset V) (f : V → U) (u : U) := ∃ v ∈ b, f v = u

/-- Uniqueness of the entire reduced scored forest in decoded names.
Only the reduction orders can differ, not the input forest. -/
theorem rigidity [LinearOrder V] [LinearOrder Y] [LinearOrder E] [LinearOrder I]
    {b : Finset V} {a : Finset Y}
    (inj : Function.Injective f) (otherInj : Function.Injective k)
    (bag : b ⊆ g.vertices) (bag' : a ⊆ h.vertices)
    (done : ¬ (candidates g b).Nonempty) (done' : ¬ (candidates h a).Nonempty)
    (lab : labels b f = labels a k)
    (rel : Related (labels b f) (whole g w f) (whole h z k)) :
    names g f = names h k ∧ whole g w f = whole h z k := by
  have L : Stable (labels b f) (whole g w f) (names g f) :=
    stable_done inj done (fun x hx => ⟨x,hx,rfl⟩)
  have R : Stable (labels b f) (whole h z k) (names h k) := by
    rw [lab]
    exact stable_done otherInj done' (fun x hx => ⟨x,hx,rfl⟩)
  have left := rel _ (.inl L)
  have right := (rel _ (.inr R)).symm
  have eq : names g f = names h k := by
    funext u
    apply propext
    constructor
    · refine stable_subset (left.stable L) ?_ u
      rw [lab]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,bag' hx,rfl⟩
    · refine stable_subset (right.stable R) ?_ u
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,bag hx,rfl⟩
  refine ⟨eq,?_⟩
  funext u v q
  exact propext ⟨recover inj otherInj eq left,recover otherInj inj eq.symm right⟩

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.supported
#print axioms URMForestLift.Reduction.Incidence.flip
#print axioms URMForestLift.Reduction.Incidence.unique_pair
#print axioms URMForestLift.Reduction.Incidence.single_score
#print axioms URMForestLift.Reduction.Incidence.detect
#print axioms URMForestLift.Reduction.Incidence.recover
#print axioms URMForestLift.Reduction.Incidence.rigidity
