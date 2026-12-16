import MathProofs.C10StrongClique.Contacts.Allowance

/-! An exclusion may use any previously excluded representative. A
transfer gives a pair-preserving permutation that realizes its required
edges, even if the actual support has additional edges. -/

namespace C10Profile.Contacts
open Ports
open C8Skeleton (Graph)

variable {n d : ℕ} {l u : Rel n}

def send (w : ℕ) (x : P n) : P n :=
  ⟨((w / 16^x.val) % 16) % (2*(n+5)),Nat.mod_lt _ (by omega)⟩

def Maps (l : Rel n) (g : Graph) (w : ℕ) :=
  (∀ x y : P n, send w x = send w y → x = y) ∧
  (∀ i : Fin (n+5), ∃ j : Fin (n+5),
    (send w (side i false) = side j false ∧ send w (side i true) = side j true) ∨
    (send w (side i false) = side j true ∧ send w (side i true) = side j false)) ∧
  ∀ x y, graph g x y = true → l (send w x) (send w y) = true

instance (g w) : Decidable (Maps l g w) := by unfold Maps; infer_instance

variable {V : Type} {G H : SimpleGraph V} {c : P n ↪ V}

def Absent (G H : SimpleGraph V) (n : ℕ) (g : Graph) :=
  ∀ c : P n ↪ V, ¬ Model G H c (graph g) (fun _ _ => true)

def Avoid (G H : SimpleGraph V) (n : ℕ) (gs : List Graph) :=
  ∀ g ∈ gs, Absent G H n g

theorem transfer {g : Graph} {w : ℕ} (m : Model G H c l u)
    (ok : Maps l g w) (a : Absent G H n g) : False := by
  let p : P n ↪ P n := ⟨send w,fun {i j} => ok.1 i j⟩
  have onto := Finite.surjective_of_injective p.injective
  apply a (p.trans c)
  refine ⟨fun x y h => m.low _ _ (ok.2.2 x y h),fun _ _ _ => rfl,?_,?_⟩
  · intro i
    change H.Adj (c (send w (side i false))) (c (send w (side i true)))
    obtain ⟨j,⟨h,e⟩|⟨h,e⟩⟩ := ok.2.1 i
    · rw [h,e]; exact m.pair j
    · rw [h,e]; exact (m.pair j).symm
  · intro x y xy
    have lift (z : V) (h : ∃ i, z = c i) : ∃ i, z = (p.trans c) i := by
      obtain ⟨i,rfl⟩ := h
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j,rfl⟩
    exact (m.cover xy).imp (lift _) (lift _)

inductive Tree (n : ℕ) where
  | basic (s : Data n)
  | leaf (p : Plan n)
  | prior (idx w : ℕ)
  | edge (x y : P n) (yes no : Tree n)

def check (d : ℕ) (gs : List Graph) (l u : Rel n) : Tree n → Bool
  | .basic s => decide (Ports.Valid d l u s)
  | .leaf p => decide (Valid d l u p)
  | .prior i w => decide (i < gs.length ∧ Maps l gs[i]! w)
  | .edge x y a b => check d gs (setEdge l x y true) u a &&
      check d gs l (setEdge u x y false) b

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]

structure Excess (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (d : ℕ) : Prop where
  sub : H ≤ G
  strong : StrongEdges G H
  free : Free G
  cap : ∀ z, G.degree z ≤ d
  big : target d < H.edgeFinset.card

theorem excludes {gs : List Graph} (e : Excess G H d) (small : SmallMatching H (n+5)) (prev : Avoid G H n gs)
    (t : Tree n) (m : Model G H c l u) (v : check d gs l u t = true) : False := by
  induction t generalizing l u with
  | basic s => exact e.big.not_ge (Ports.bound (s := s) m e.sub e.strong e.free e.cap
      (of_decide_eq_true v))
  | leaf p => exact e.big.not_ge (Contacts.sound m e.sub e.strong e.free e.cap small p (of_decide_eq_true v))
  | prior i w =>
    have h : i < gs.length ∧ Maps l gs[i]! w := of_decide_eq_true v
    have mem : gs[i]! ∈ gs := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem h.1]
      exact List.getElem_mem h.1
    exact transfer m h.2 (prev _ mem)
  | edge x y a b ha hb =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true _ _ |>.mp v
    by_cases xy : G.Adj (c x) (c y)
    · apply ha ⟨?_,m.high,m.pair,m.cover⟩ yes
      intro i j h
      unfold setEdge at h
      split at h
      · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact xy
        · exact xy.symm
      exact m.low i j h
    · apply hb ⟨m.low,?_,m.pair,m.cover⟩ no
      intro i j h
      unfold setEdge
      split
      · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (xy h).elim
        · exact (xy h.symm).elim
      exact m.high _ _ h

def Certified (d : ℕ) (gs : List Graph) (g : Graph) (t : Tree n) :=
  check d gs (graph g) (fun _ _ => true) t = true

instance (gs g) (t : Tree n) : Decidable (Certified d gs g t) := by unfold Certified; infer_instance

theorem add {gs : List Graph} {g : Graph} {t : Tree n}
    (e : Excess G H d) (small : SmallMatching H (n+5)) (prev : Avoid G H n gs)
    (v : Certified d gs g t) : Avoid G H n (g :: gs) := by
  intro h mem
  rcases List.mem_cons.mp mem with rfl|hm
  · exact fun _ m => excludes e small prev t m v
  · exact prev _ hm

end C10Profile.Contacts
