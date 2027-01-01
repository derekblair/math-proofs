import MathProofs.HasseJump.CliqueBatch

/-! # An upper endpoint for the search over palettes

Give each vertex a permanent colour. An extra colour lets the empty
constructor work even when the vertex type is empty.
-/

namespace HasseJump.Clique.Search
open Term Finset

variable {n : ℕ}

private theorem isolates (d : Bool) (S : Finset (Fin n)) :
    ∃ t : Term (Fin n) (Fin (n+1)), t.Valid ∧ t.verts = S ∧
      (∀ x ∈ S, t.color x = x.castSucc) ∧ ∀ x y, ¬ t.edge d x y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.empty 0,trivial,rfl,by simp,fun _ _ => id⟩
  | @insert x S hx ih =>
    obtain ⟨t,ok,supp,col,absent⟩ := ih
    refine ⟨.fork (.leaf x x.castSucc) t,⟨trivial,ok,?_⟩,?_,?_,?_⟩
    · simp [verts,supp,hx]
    · rw [verts,verts,supp,singleton_union]
    · intro y hy
      by_cases e : y = x
      · subst y
        simp [color,verts]
      · rw [color,verts,ite_eq_right (show y ∉ ({x} : Finset (Fin n)) from
          fun h => e (mem_singleton.mp h))]
        exact col y ((mem_insert.mp hy).resolve_left e)
    · intro a b
      simp [edge,absent]

private theorem addPairs (d : Bool) (E : Finset (Fin n × Fin n)) (irr : ∀ x, (x,x) ∉ E) :
    ∃ t : Term (Fin n) (Fin (n+1)), t.Valid ∧ (∀ x, x ∈ t.verts) ∧
      (∀ x, t.color x = x.castSucc) ∧
      ∀ x y, t.edge d x y ↔ (x,y) ∈ E ∨ (d = false ∧ (y,x) ∈ E) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨t,ok,supp,col,absent⟩ := isolates (n := n) d univ
    exact ⟨t,ok,by simp [supp],fun x => col x (mem_univ _),by simp [absent]⟩
  | @insert p E _ ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨t,ok,supp,col,arcs⟩ := ih (fun x h => irr x (mem_insert_of_mem h))
    have same (x y : Fin n) : x.castSucc = y.castSucc ↔ x = y :=
      ⟨fun e => Fin.ext (congrArg (@Fin.val (n+1)) e),fun e => congrArg Fin.castSucc e⟩
    have ne : a.castSucc ≠ b.castSucc := by
      intro eq
      have e := (same a b).mp eq
      subst b
      exact irr a (mem_insert_self _ _)
    refine ⟨.link a.castSucc b.castSucc t,⟨ok,ne⟩,supp,col,?_⟩
    intro x y
    simp only [edge,arcs,rect,col,same,mem_insert,Prod.mk.injEq]
    tauto

/-- A loopless target has an expression on at most one more colour than
vertices. For an undirected interpretation require a symmetric target. -/
theorem cap {d : Bool} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (irr : ∀ x, ¬ G x x) (symm : d = false → ∀ x y, G x y → G y x) :
    ∃ t : Term (Fin n) (Fin (n+1)), t.Presents d G := by
  let E := univ.filter fun p : Fin n × Fin n => G p.1 p.2
  have mem (x y : Fin n) : (x,y) ∈ E ↔ G x y := by simp [E]
  obtain ⟨t,ok,supp,_,arcs⟩ := addPairs d E (fun x h => irr x ((mem x x).mp h))
  refine ⟨t,ok,supp,?_⟩
  intro x y
  rw [arcs,mem,mem]
  exact ⟨fun h => h.elim id (fun e => symm e.1 y x e.2),Or.inl⟩

end HasseJump.Clique.Search
