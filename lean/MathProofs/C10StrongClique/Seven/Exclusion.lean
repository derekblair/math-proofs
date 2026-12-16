import MathProofs.C10StrongClique.Seven.Support

/-! An optional support edge is impossible if it completes a ten-cycle
or realizes an already excluded scaffold on the same selected pairs. -/

namespace C10Profile.Seven
open C8Skeleton (Graph)

variable {V : Type} {G H : SimpleGraph V} {c : P ↪ V} {g u : Graph}

def relabel (w : ℕ) (p : P) : P :=
  let a := atPos w p.1.val
  (a.1, xor a.2 p.2)

def Maps (g h : Graph) (x y : P) (w : ℕ) : Prop :=
  (∀ a b, relabel w a = relabel w b → a=b) ∧
  ∀ a b, conn h a b = true →
    conn g (relabel w a) (relabel w b) = true ∨
    (relabel w a = x ∧ relabel w b = y) ∨ (relabel w a = y ∧ relabel w b = x)

instance (g h x y w) : Decidable (Maps g h x y w) := by unfold Maps; infer_instance

theorem maps_found {h : Graph} {x y w} (M : Model G H c g) (ok : Maps g h x y w)
    (xy : G.Adj (c x) (c y)) : Found G H h := by
  let a : P ↪ P := ⟨relabel w,fun {i j} => ok.1 i j⟩
  refine ⟨a.trans c,?_,?_⟩
  · intro p q e
    change G.Adj (c (relabel w p)) (c (relabel w q))
    rcases ok.2 p q e with r|⟨l,r⟩|⟨l,r⟩
    · exact M.edge _ _ r
    · rw [l,r]; exact xy
    · rw [l,r]; exact xy.symm
  · intro i
    change H.Adj (c (relabel w (i,false))) (c (relabel w (i,true)))
    unfold relabel
    cases e : atPos w i.val with
    | mk j b =>
      cases b
      · exact M.pair j
      · exact (M.pair j).symm

/-- First coordinate zero indicates a return path. A positive coordinate
is a one-based index in the earlier part of the list. -/
def Ban (prior : List Graph) (g : Graph) (x y : P) (t : ℕ × ℕ) : Prop :=
  if t.1 = 0 then route g t.2 9 x y = true
  else t.1-1 < prior.length ∧ Maps g prior[t.1-1]! x y t.2

instance (prior g x y t) : Decidable (Ban prior g x y t) := by unfold Ban; infer_instance

def Encloses (prior : List Graph) (g u : Graph) (T : List (List (ℕ × ℕ))) : Prop :=
  (∀ x y, conn u x y = conn u y x) ∧
  ∀ x y, num x < num y → conn u x y = false → Ban prior g x y (T[num x]!)[num y]!

instance (prior g u T) : Decidable (Encloses prior g u T) := by unfold Encloses; infer_instance

theorem upper_edges {prior T} (M : Model G H c g) (free : Free G)
    (prev : Avoid G H prior) (ok : Encloses prior g u T) :
    ∀ p q, G.Adj (c p) (c q) → conn u p q = true := by
  have f (p q : P) (lt : num p < num q) (pq : G.Adj (c p) (c q)) : conn u p q = true := by
    by_contra! h
    have b := ok.2 p q lt (Bool.eq_false_iff.mpr h)
    unfold Ban at b
    split at b
    · exact path9 M free b pq
    · have mem : prior[(T[num p]!)[num q]!.1-1]! ∈ prior := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem b.1]
        exact List.getElem_mem b.1
      exact prev _ mem (maps_found M b.2 pq)
  intro p q e
  have ni : ∀ i j, num i = num j → i = j := by decide +kernel
  rcases lt_or_gt_of_ne (show num p ≠ num q from fun h => e.ne (congrArg c (ni p q h))) with h|h
  · exact f p q h e
  · rw [ok.1]; exact f q p h e.symm

/-- A missing pair of a proposed root must be met by the exterior
endpoint. Two return paths can therefore rule that root out. -/
def Blocked (g u : Graph) (x : P) (t : ℕ × ℕ × ℕ) : Prop :=
  let i : Fin 7 := ⟨t.1%7, Nat.mod_lt _ (by decide)⟩
  x.1 ≠ i ∧ conn u x (i,false) = false ∧ conn u x (i,true) = false ∧
    route g t.2.1 8 x (i,false) = true ∧ route g t.2.2 8 x (i,true) = true

instance (g u x t) : Decidable (Blocked g u x t) := by unfold Blocked; dsimp only; infer_instance

def active (a : ℕ) (x : P) : Bool := a.testBit (num x)

theorem root_active {a : ℕ} {T : List (ℕ × ℕ × ℕ)} (M : Model G H c g)
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (upper : ∀ p q, G.Adj (c p) (c q) → conn u p q = true)
    (check : ∀ p, active a p = false → Blocked g u p T[num p]!)
    (p : P) {z : V} (oz : Off c z) (pz : H.Adj (c p) z) : active a p = true := by
  by_contra! no
  let t := T[num p]!
  let i : Fin 7 := ⟨t.1%7,Nat.mod_lt _ (by decide)⟩
  obtain ⟨neq,l,r,u0,u1⟩ := check p (Bool.eq_false_iff.mpr no)
  rcases strong pz (M.pair i) with e|e|e|e|e|e|e|e
  · exact neq (congrArg Prod.fst (c.injective e))
  · exact neq (congrArg Prod.fst (c.injective e))
  · exact oz _ e
  · exact oz _ e
  · exact Bool.false_ne_true (l.symm.trans (upper _ _ e))
  · exact Bool.false_ne_true (r.symm.trans (upper _ _ e))
  · exact path8 M free u0 oz (sub pz).symm e
  · exact path8 M free u1 oz (sub pz).symm e

end C10Profile.Seven
