import URMInflateRun
import URMJoinForest

namespace URMForestLift.Reduction
open Finset
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r h z : Tree E V} {b : Finset V} {w : E → W}
    {l d : List (V × Option E)} {a c : Set E} {p q : E → V × V} {s t : E → Prop}

/-- The child describes the full input and the scan describes the surviving
names. Their retention decisions compose by this rule. -/
def Replays (g r : Tree E V) (a : Set E) (s t : E → Prop) :=
  ∀ i ∈ a, t i ↔ i ∈ g.edges ∧ (i ∈ r.edges → s i)

theorem Replays.copy (tr : Trace w b g l r)
    (child : On g.ends w a (fun e => e ∈ g.edges))
    (rep : Replays g r a s t) (i : E) (hi : i ∈ r.edges) : t i ↔ s i := by
  have old := (Trace.paths g w b tr).1 hi
  rw [rep i (child.sub i old)]
  simp [old,hi]

theorem Replays.safe (tr : Trace w b g l r)
    (child : On g.ends w a (fun e => e ∈ g.edges)) (rep : Replays g r a s t)
    (selected : E → Prop) (ok : ∀ i ∈ a, selected i → i ∈ g.edges) :
    (∀ i ∈ a, selected i → t i) ↔ ∀ i ∈ r.edges, selected i → s i := by
  constructor
  · intro full i hi sel
    exact (rep.copy tr child i hi).mp (full i (child.sub i ((Trace.paths g w b tr).1 hi)) sel)
  · intro small i hi sel
    exact (rep i hi).mpr ⟨ok i hi sel,fun old => small i old sel⟩

/-- A single forest on the original, disjoint occurrence sets, with a
decision formula for every occurrence. First open the right trace against
the left summary, then the left trace against the full right input. -/
theorem Trace.inflate_join (tr : Trace w b g l r) (ts : Trace w b h d z)
    (left : On g.ends w a (fun e => e ∈ g.edges))
    (right : On h.ends w c (fun e => e ∈ h.edges))
    (dis : Disjoint a c) (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ b)
    (inside : ∀ i ∈ c, (h.ends i).1 ∈ h.vertices ∧ (h.ends i).2 ∈ h.vertices)
    (lr : ∀ i ∈ r.edges, p i = r.ends i) (rz : ∀ i ∈ z.edges, p i = z.ends i)
    (lg : ∀ i ∈ a, q i = g.ends i) (rh : ∀ i ∈ c, q i = h.ends i)
    (small : On p w (↑r.edges ∪ ↑z.edges : Set E) s) :
    ∃ t, On q w (a ∪ c : Set E) t ∧ Replays g r a s t ∧ Replays h z c s t := by
  let mid := fun i => if i ∈ r.edges then r.ends i else q i
  have sub : (↑r.edges : Set E) ⊆ a :=
    fun i hi => left.sub i ((Trace.paths g w b tr).1 hi)
  have apart : Disjoint (↑r.edges : Set E) c := dis.mono_left sub
  have first (i) (hi : i ∈ r.edges) : mid i = r.ends i := if_pos hi
  have second (i) (hi : i ∈ c) : mid i = q i :=
    if_neg (fun hit => Set.disjoint_left.mp apart hit hi)
  obtain ⟨out,other⟩ := tr.join_exteriors h c sep inside
  have extR : Exterior h b (fun j : ↥r.edges => mid j.val) := by
    have eq : (fun j : ↥r.edges => mid j.val) = (fun j : ↥r.edges => r.ends j.val) :=
      funext fun j => first _ j.property
    rw [eq]
    exact other
  have extL : Exterior g b (fun j : ↥c => q j.val) := by
    have eq : (fun j : ↥c => q j.val) = (fun j : ↥c => h.ends j.val) :=
      funext fun j => rh _ j.property
    rw [eq]
    exact out
  rw [Set.union_comm] at small
  obtain ⟨u,run,restored,stable⟩ := ts.inflate right apart.symm extR rz
    (fun i hi => (second i hi).trans (rh i hi))
    (fun i hi => (lr i hi).trans (first i hi).symm) small
  rw [Set.union_comm] at run
  obtain ⟨t,full,finalL,finalR⟩ := tr.inflate left dis extL first lg second run
  refine ⟨t,full,?_,?_⟩
  · intro i hi
    rw [finalL i hi]
    exact and_congr_right fun _ => forall_congr' fun hr => stable i hr
  · intro i hi
    exact (finalR i hi).trans (restored i hi)

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Replays.copy
#print axioms URMForestLift.Reduction.Replays.safe
#print axioms URMForestLift.Reduction.Trace.inflate_join
