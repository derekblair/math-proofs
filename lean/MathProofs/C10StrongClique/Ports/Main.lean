import MathProofs.C10StrongClique.Ports.Bank4
import MathProofs.C10StrongClique.Ports.Bank5
import MathProofs.C10StrongClique.Ports.Bank6
import MathProofs.C10StrongClique.Ports.Bank7
import MathProofs.C10StrongClique.Ports.Spokes

namespace C10Profile.Ports
open Scaffold
open C8Skeleton (Graph)

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d n : ℕ}

omit [DecidableRel H.Adj] in
theorem realize_model {bank : List Graph}
    (cap : ∀ v, G.degree v ≤ d)
    (small : SmallMatching H (n+5))
    (realize : ∀ {s : ℕ → V}, Paired H s (n+5) → Occurs G s (n+5) bank)
    {a : Exchange.I (n+5) ↪ V} (edges : ∀ i, H.Adj (a (i,false)) (a (i,true))) :
    ∃ g ∈ bank, ¬ Range.high (n+5) (d+1) g ∧
      ∃ c : P n ↪ V, Model G H c (graph g) (fun _ _ => true) := by
  classical
  obtain ⟨s,hi,he⟩ := labels (fun i b => a (i,b)) a.injective edges (by omega)
  obtain ⟨g,hg,⟨r⟩⟩ := realize (s := s) ⟨hi,he⟩
  have size := r.size
  let c : P n ↪ V := ⟨fun i => r.lab i,fun i j e =>
    Fin.ext (r.injective _ _ (by omega) (by omega) e)⟩
  have match' (i : Fin (n+5)) : H.Adj (c (side i false)) (c (side i true)) :=
    r.before_adj he i.isLt
  let p : Exchange.I (n+5) ↪ V := ⟨fun t => c (side t.1 t.2),by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have b := congrArg Fin.val (c.injective h)
    change 2*i.val + x.toNat = 2*j.val + y.toNat at b
    cases x <;> cases y <;> simp at b ⊢ <;> omega⟩
  have base := Exchange.basic (H := H) (c := p) ⟨match',small⟩
  refine ⟨g,hg,fun a => ?_,c,?_⟩
  · have := Range.forces r a cap
    omega
  refine ⟨fun i j h => r.edge _ _ (by omega) (by omega) h,fun _ _ _ => rfl,match',?_⟩
  intro x y xy
  by_contra! h
  exact base.1 x y xy (fun _ => h.1 _) (fun _ => h.2 _)

theorem upper {bank seeds : List Graph}
    (covered : ∀ g ∈ bank, Range.high (n+5) (d+1) g ∨ g ∈ seeds)
    (all_checked : ∀ g ∈ seeds, ∃ t : Cert n, Verified d g t)
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ v, G.degree v ≤ d)
    (small : SmallMatching H (n+5))
    (realize : ∀ {s : ℕ → V}, Paired H s (n+5) → Occurs G s (n+5) bank)
    {a : Exchange.I (n+5) ↪ V} (edges : ∀ i, H.Adj (a (i,false)) (a (i,true))) :
    H.edgeFinset.card ≤ target d := by
  obtain ⟨g,hg,ok,c,m⟩ := realize_model cap small realize (a := a) edges
  obtain ⟨t,ht⟩ := all_checked _ ((covered g hg).resolve_left ok)
  exact sound sub strong free cap t m ht

theorem cap_four (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ 4) {a : Exchange.I 5 ↪ V} (m : Exchange.Maximum H a) :
    H.edgeFinset.card ≤ 18 :=
  upper (n := 0) (d := 4) Cap4.covered Cap4.all_checked sub strong free cap m.small
    (five sub strong free) (a := a) m.edges

theorem cap_five (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ 5) {a : Exchange.I 6 ↪ V} (m : Exchange.Maximum H a) :
    H.edgeFinset.card ≤ 22 :=
  upper (n := 1) (d := 5) Cap5.covered Cap5.all_checked sub strong free cap m.small
    (six sub strong free) (a := a) m.edges

theorem cap_six (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ 6) {a : Exchange.I 6 ↪ V} (m : Exchange.Maximum H a) :
    H.edgeFinset.card ≤ 28 := by
  obtain ⟨g,hg,_,c,M⟩ := realize_model (n := 1) cap m.small (six sub strong free) (a := a) m.edges
  rw [Cap6.full,List.mem_cons] at hg
  rcases hg with rfl|h
  · exact Cap6.last M sub strong free cap
  obtain ⟨t,ht⟩ := Cap6.all_checked _ h
  exact sound sub strong free cap t M ht

theorem cap_seven (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ 7) {a : Exchange.I 7 ↪ V} (m : Exchange.Maximum H a) :
    H.edgeFinset.card ≤ 34 :=
  upper (n := 2) (d := 7) Cap7.covered Cap7.all_checked sub strong free cap m.small
    (seven sub strong free) (a := a) m.edges

end C10Profile.Ports
