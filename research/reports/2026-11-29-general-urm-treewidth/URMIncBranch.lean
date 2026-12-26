import URMIncTrace

namespace URMForestLift.Reduction.Incidence
open Finset
variable {E V U W : Type} {g : Tree E V} {f : V → U} {w : E → W}
    {x : V} {i j : E} {B S : U → Prop}

def names (g : Tree E V) (f : V → U) (u : U) := ∃ v ∈ g.vertices, f v = u

theorem names_free {u : U} (h : ¬ names g f u) : Free (whole g w f) u :=
  free_net (fun i hi => ⟨fun a => h ⟨_,(g.inside i hi).1,a⟩,
    fun b => h ⟨_,(g.inside i hi).2,b⟩⟩)

theorem stable_subset (h : Stable B (whole g w f) S) (bag : ∀ u, B u → names g f u)
    (u) (hu : S u) : names g f u := by
  by_contra miss
  exact (names_free (w := w) miss).no_fork ((h u hu).resolve_left (fun b => miss (bag u b)))

open Classical in
noncomputable def chooseColor (P : Fin 3 → Prop) : Fin 3 :=
  if h : ∃ i, P i then h.choose else 0

theorem chooseColor_eq {P : Fin 3 → Prop} {k : Fin 3}
    (hit : P k) (unique : ∀ l, P l → l = k) : chooseColor P = k := by
  have h : ∃ i, P i := ⟨k,hit⟩
  rw [chooseColor,dif_pos h]
  exact unique _ h.choose_spec

variable [LinearOrder V]

def side (g : Tree E V) (x : V) (i : E) :=
  Path g.ends (fun e => e ∈ g.edges ∧ e ≠ i) (other g x i)

theorem side_unique (a : i ∈ incident g x) (b : j ∈ incident g x)
    (h : side g x i (other g x j)) : i = j := by
  by_contra ne
  have link : Path g.ends (fun e => e ∈ g.edges ∧ e ≠ i) (other g x j) x := by
    have d := direct (p := g.ends) (s := fun e => e ∈ g.edges ∧ e ≠ i)
      j ⟨(mem_filter.mp b).1,ne.symm⟩
    rcases around b with k|k <;> rw [k] at d
    · exact reversePath d
    · exact d
  have path := Relation.ReflTransGen.trans h link
  apply g.bridge i (mem_filter.mp a).1
  rcases around a with k|k <;> rw [k]
  · exact reversePath path
  · exact path

theorem side_step (a : i ∈ incident g x) (hj : j ∈ g.edges)
    (u : (g.ends j).1 ≠ x) (v : (g.ends j).2 ≠ x) :
    side g x i (g.ends j).1 ↔ side g x i (g.ends j).2 := by
  have ne : j ≠ i := by
    rintro rfl
    exact not_or.mpr ⟨u,v⟩ (mem_filter.mp a).2
  have d := direct (p := g.ends) (s := fun e => e ∈ g.edges ∧ e ≠ i) j ⟨hj,ne⟩
  exact ⟨fun h => Relation.ReflTransGen.trans h d,
    fun h => Relation.ReflTransGen.trans h (reversePath d)⟩

variable [LinearOrder E]

/-- Three different branches really can take independent colors.
The bridge tests ensure the far ends lie on different sides. -/
theorem branch (inj : Function.Injective f) (deg : 3 ≤ (incident g x).card)
    (hx : x ∈ g.vertices) : Fork (whole g w f) (names g f) (f x) := by
  let e : Fin (incident g x).card ↪o E := (incident g x).orderEmbOfFin rfl
  let pick (k : Fin 3) := e ⟨k.val,lt_of_lt_of_le k.isLt deg⟩
  have mem (k) : pick k ∈ incident g x := (incident g x).orderEmbOfFin_mem rfl _
  have unique : Function.Injective pick :=
    fun _ _ eq => Fin.ext (congrArg Fin.val (e.injective eq))
  let P (u : U) (k : Fin 3) := ∃ v, f v = u ∧ side g x (pick k) v
  let c (u) := chooseColor (P u)
  have get (v k) : P (f v) k ↔ side g x (pick k) v := by
    constructor
    · rintro ⟨z,eq,h⟩
      exact inj eq ▸ h
    · exact fun h => ⟨v,rfl,h⟩
  have color (k) : c (f (other g x (pick k))) = k := by
    apply chooseColor_eq ((get (other g x (pick k)) k).mpr Relation.ReflTransGen.refl)
    exact fun l hl => unique (side_unique (mem l) (mem k) ((get _ l).mp hl))
  refine ⟨c,⟨c,legal_net.mpr ?_,fun _ _ => rfl⟩,?_⟩
  · intro j hj a b _
    apply congrArg chooseColor
    funext k
    exact propext (((get _ k).trans (side_step (mem k) hj
      (fun eq => a (congrArg f eq)) (fun eq => b (congrArg f eq)))).trans (get _ k).symm)
  · rintro k ⟨d,law,eq⟩
    have hi := (mem_filter.mp (mem k)).1
    have link := legal_net.mp law (pick k) hi trivial trivial trivial
    have memV := g.inside (pick k) hi
    have both : other g x (pick k) ∈ g.vertices ∧ d (f x) = d (f (other g x (pick k))) := by
      rcases around (mem k) with a|a <;> rw [a] at memV link
      · exact ⟨memV.2,link⟩
      · exact ⟨memV.1,link.symm⟩
    have bad := both.2
    rw [eq _ ⟨_,hx,rfl⟩,eq _ ⟨_,both.1,rfl⟩] at bad
    have ne := inj.ne (away (mem k))
    have impossible : (0 : Fin 3) = 1 := by simpa [probe,ne,color,mark] using bad
    exact (by decide : (0 : Fin 3) ≠ 1) impossible

theorem stable_done {b : Finset V} (inj : Function.Injective f)
    (done : ¬ (candidates g b).Nonempty) (bag : ∀ x ∈ b, B (f x)) :
    Stable B (whole g w f) (names g f) := by
  rintro _ ⟨x,hx,rfl⟩
  by_cases hit : x ∈ b
  · exact .inl (bag x hit)
  right
  refine branch inj ?_ hx
  by_contra! lt
  exact done ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hit⟩,by omega⟩⟩

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.names_free
#print axioms URMForestLift.Reduction.Incidence.stable_subset
#print axioms URMForestLift.Reduction.Incidence.chooseColor_eq
#print axioms URMForestLift.Reduction.Incidence.side_unique
#print axioms URMForestLift.Reduction.Incidence.side_step
#print axioms URMForestLift.Reduction.Incidence.branch
#print axioms URMForestLift.Reduction.Incidence.stable_done
