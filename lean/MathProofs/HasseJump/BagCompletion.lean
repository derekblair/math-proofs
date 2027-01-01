import MathProofs.HasseJump.Frontier

/-! # Greedy width-preserving completion

Test one unordered pair at a time. A rejected pair cannot fit into
any later decomposition at the same allowance. In particular, a
single scan makes every bag of every final certificate a clique.
-/

namespace HasseJump.Frontier.Exact.Completion

variable {V : Type} {G H : V → V → Prop} {k : ℕ}

def joinPair (G : V → V → Prop) (p : V × V) (x y : V) : Prop :=
  G x y ∨ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)

def Inside (G H : V → V → Prop) : Prop := ∀ x y, G x y → H x y

theorem restrictWidth (sub : Inside G H) (width : TreewidthLE H k) : TreewidthLE G k := by
  obtain ⟨D⟩ := width
  exact ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,D.small,D.home,D.occurs,
    D.above,D.connected,fun x y e => D.edge x y (sub x y e)⟩⟩

/-- The service sees only a graph. The allowance is fixed for the whole scan. -/
def fill (ask : (V → V → Prop) → Bool) (G : V → V → Prop) :
    List (V × V) → V → V → Prop
  | [] => G
  | p :: ps => fill ask (if ask (joinPair G p) then joinPair G p else G) ps

def Decides (ask : (V → V → Prop) → Bool) (k : ℕ) : Prop :=
  ∀ G, ask G = true ↔ TreewidthLE G k

def Sealed (G : V → V → Prop) (k : ℕ) : Prop :=
  ∀ x y, TreewidthLE (joinPair G (x,y)) k → G x y

theorem scan {ask : (V → V → Prop) → Bool} (ok : Decides ask k)
    (width : TreewidthLE G k) (ps : List (V × V)) :
    let H := fill ask G ps
    Inside G H ∧ TreewidthLE H k ∧
      ∀ p ∈ ps, TreewidthLE (joinPair H p) k → H p.1 p.2 ∧ H p.2 p.1 := by
  induction ps generalizing G with
  | nil => exact ⟨fun _ _ e => e,width,fun _ m => (List.not_mem_nil m).elim⟩
  | cons p ps ih =>
    let J := if ask (joinPair G p) then joinPair G p else G
    have sub : Inside G J := by
      intro x y e
      unfold J
      split
      · exact .inl e
      · exact e
    have good : TreewidthLE J k := by
      unfold J
      split
      · exact (ok _).mp (by assumption)
      · exact width
    obtain ⟨larger,valid,tail⟩ := ih (G := J) good
    have inc : Inside G (fill ask J ps) := fun x y e => larger x y (sub x y e)
    refine ⟨inc,valid,?_⟩
    intro q m fits
    rcases List.mem_cons.mp m with eq | later
    · subst q
      have grow : Inside (joinPair G p) (joinPair (fill ask J ps) p) :=
        fun x y e => Or.imp (inc x y) id e
      have yes : ask (joinPair G p) = true := (ok _).mpr (restrictWidth grow fits)
      have accepted : Inside (joinPair G p) J := by
        unfold J
        rw [if_pos yes]
        exact fun _ _ e => e
      exact ⟨larger _ _ (accepted _ _ (.inr (.inl ⟨rfl,rfl⟩))),
        larger _ _ (accepted _ _ (.inr (.inr ⟨rfl,rfl⟩)))⟩
    · exact tail q later fits

/-- Either orientation in the scan suffices. The base contains the diagonal. -/
theorem fill_spec {ask : (V → V → Prop) → Bool} (ok : Decides ask k)
    (width : TreewidthLE G k) (ps : List (V × V))
    (all : ∀ x y, G x y ∨ (x,y) ∈ ps ∨ (y,x) ∈ ps) :
    let H := fill ask G ps
    Inside G H ∧ TreewidthLE H k ∧ Sealed H k := by
  obtain ⟨inc,good,done⟩ := scan ok width ps
  refine ⟨inc,good,fun x y fit => ?_⟩
  rcases all x y with old | fwd | rev
  · exact inc x y old
  · exact (done _ fwd fit).1
  · have swap : Inside (joinPair (fill ask G ps) (y,x)) (joinPair (fill ask G ps) (x,y)) :=
      fun _ _ e => Or.imp id Or.symm e
    exact (done _ rev (restrictWidth swap fit)).2

theorem Sealed.adj (closed : Sealed H k) (D : Decomposition H k) {i : D.Node}
    {x y : V} (a : x ∈ D.bag i) (b : y ∈ D.bag i) : H x y := by
  apply closed x y
  refine ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,D.small,D.home,D.occurs,
    D.above,D.connected,?_⟩⟩
  rintro u v (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact D.edge u v e
  · exact ⟨i,a,b⟩
  · exact ⟨i,b,a⟩

end HasseJump.Frontier.Exact.Completion
