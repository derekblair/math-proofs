import MathProofs.Erdos151.RamseyQuietWindows

/-! A separate reduction of the finite input of the older proof.
The direct proof in RamseyActive63 does not import this module. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*}

/-- The second argument counts edges, not ordered incidences. -/
def SixWindow (q e : ℕ) : Prop :=
  (q = 19 ∧ e = 36) ∨ (q = 20 ∧ (e = 43 ∨ e = 44)) ∨
    (q = 21 ∧ (e = 50 ∨ e = 51 ∨ e = 52))

def MaxRow (G : SimpleGraph V) (Q J : Finset V) : Prop :=
  Maximal (fun I : Finset V => I ⊆ Q ∧ Independent G I) J

def MissesSix (G : SimpleGraph V) (Q J : Finset V) : Prop :=
  ∃ I ⊆ Q, I.card = 6 ∧ Independent G I ∧ Disjoint I J

/-- A loop would allow all six rows to be identical. After loops are
excluded, only cliques on six distinct maximal rows need to be tested. -/
structure MaxRowTests (G : SimpleGraph V) (Q : Finset V) : Prop where
  single : ∀ J, MaxRow G Q J → MissesSix G Q J
  six : ∀ D : Finset (Finset V), D.card = 6 → (∀ J ∈ D, MaxRow G Q J) →
    ∃ J ∈ D, ∃ K ∈ D, J ≠ K ∧ MissesSix G Q (J ∪ K)

def WindowTests (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2 * e → MaxRowTests G Q

variable [Fintype V] {G : SimpleGraph V} {Q : Finset V}

theorem six_window (h : Thin G Q 6) (lo : 19 ≤ Q.card) (hi : Q.card ≤ 21)
    (small : mass G Q ≤ 2 * (8 * Q.card - 116)) :
    ∃ e, SixWindow Q.card e ∧ mass G Q = 2 * e := by
  obtain ⟨e,even⟩ := mass_even G Q
  have floor := h.six_cut_floor
  refine ⟨e,?_,even⟩
  unfold SixWindow
  have casesQ : Q.card = 19 ∨ Q.card = 20 ∨ Q.card = 21 := by omega
  rcases casesQ with q | q | q <;> rw [q] at floor
  · have : cutFloor 6 19 = 36 := by decide
    omega
  · have : cutFloor 6 20 = 43 := by decide
    omega
  have : cutFloor 6 21 = 50 := by decide
  omega

theorem WindowTests.noSix (p : WindowTests V) : NoSix V := by
  intro G Q h lo hi small W size row rows
  obtain ⟨e,w,m⟩ := six_window h lo hi small
  have test := p h w m
  have enlarge (a) (i : a ∈ W) : ∃ J, row a ⊆ J ∧ MaxRow G Q J :=
    exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ Q ∧ Independent G I) (row a) (rows a i)
  choose! f sub mx using enlarge
  by_contra fail
  have inj : Set.InjOn f ↑W := by
    intro a i b j eq
    by_contra ne
    obtain ⟨I,s,n,g,d⟩ := test.single _ (mx a i)
    have t : row b ⊆ f a := by rw [eq]; exact sub b j
    exact fail ⟨a,i,b,j,ne,I,s,n,g,Disjoint.mono_right (union_subset (sub a i) t) d⟩
  have big : (W.image f).card = 6 := (card_image_of_injOn inj).trans size
  have maximal (J) (i : J ∈ W.image f) : MaxRow G Q J := by
    obtain ⟨a,j,rfl⟩ := mem_image.mp i
    exact mx a j
  obtain ⟨J,i,K,j,ne,I,s,n,g,d⟩ := test.six _ big maximal
  obtain ⟨a,u,rfl⟩ := mem_image.mp i
  obtain ⟨b,v,rfl⟩ := mem_image.mp j
  exact fail ⟨a,u,b,v,fun eq => ne (congrArg f eq),I,s,n,g,
    Disjoint.mono_right (union_subset_union (sub a u) (sub b v)) d⟩

end Erdos151.ActiveCuts
