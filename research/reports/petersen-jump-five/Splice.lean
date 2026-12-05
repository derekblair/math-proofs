import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Lean.Elab.Tactic.Omega

namespace PetersenFiveSplice

variable {V I : Type*}

/-- Connectivity after joining connected fragments. The actual graph only
needs a connected quotient and one actual connecting edge per quotient edge. -/
theorem preconnected_of_joined_fragments (G : SimpleGraph V) (Q : SimpleGraph I)
    (label : V → I)
    (within : ∀ x y, label x = label y → G.Reachable x y)
    (links : ∀ i j, Q.Adj i j → ∃ x y, label x=i ∧ label y=j ∧ G.Adj x y)
    (h : Q.Preconnected) : G.Preconnected := by
  have lift : ∀ {i j}, Q.Walk i j → ∀ {x y}, label x=i → label y=j → G.Reachable x y := by
    intro i j p
    induction p with
    | nil =>
      intro x y hx hy
      exact within x y (hx.trans hy.symm)
    | cons e p ih =>
      intro x y hx hy
      obtain ⟨a,b,ha,hb,edge⟩ := links _ _ e
      have hxa := within x a (hx.trans ha.symm)
      have hby := ih hb hy
      exact hxa.trans (edge.reachable.trans hby)
  intro x y
  obtain ⟨p⟩ := h (label x) (label y)
  exact lift p rfl rfl

variable [DecidableEq V]

private theorem support_full_if_closed {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} (hp : p.IsPath) (connected : G.Preconnected)
    (closed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support) :
    p.IsHamiltonian := by
  apply hp.isHamiltonian_of_mem
  intro y
  have go : ∀ {a b}, G.Walk a b → a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | cons e _ ih =>
      intro ha
      exact ih (closed _ ha _ e)
  obtain ⟨q⟩ := connected s y
  exact go q p.start_mem_support

/-- The degree constraints can be stated without a decidability instance:
distinct endpoints have at most one neighbor; every vertex has at most two. -/
theorem hamilton_from_path_degrees {G : SimpleGraph V} {s t : V}
    (hst : s≠t) (connected : G.Preconnected)
    (ds : ∀ a b, G.Adj s a → G.Adj s b → a=b)
    (dt : ∀ a b, G.Adj t a → G.Adj t b → a=b)
    (cap : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a=b ∨ a=c ∨ b=c) :
    ∃ p : G.Walk s t, p.IsHamiltonian := by
  obtain ⟨p,hp⟩ := connected.exists_isPath s t
  have pos : 0<p.length := by
    by_contra! h
    have h0 : p.length=0 := by omega
    exact hst (by simpa [h0] using p.getVert_length)
  refine ⟨p,support_full_if_closed hp connected ?_⟩
  intro x hx y edge
  obtain ⟨i,rfl,hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  by_cases i0 : i=0
  · subst i
    have e : G.Adj s (p.getVert 1) := by simpa using p.adj_getVert_succ (i:=0) pos
    rw [ds y (p.getVert 1) (by simpa using edge) e]
    exact p.getVert_mem_support 1
  · by_cases it : i=p.length
    · subst i
      have h : p.length-1+1=p.length := by omega
      have e := p.adj_getVert_succ (i:=p.length-1) (by omega)
      rw [h,p.getVert_length] at e
      rw [dt y (p.getVert (p.length-1)) (by simpa using edge) e.symm]
      exact p.getVert_mem_support _
    · have h : i-1+1=i := by omega
      have e := p.adj_getVert_succ (i:=i-1) (by omega)
      rw [h] at e
      have f := p.adj_getVert_succ (i:=i) (by omega)
      have ne : p.getVert (i-1) ≠ p.getVert (i+1) := by
        intro h
        have eq := hp.getVert_injOn (show i-1≤p.length from by omega)
          (show i+1≤p.length from by omega) h
        omega
      rcases cap _ _ _ y e.symm f edge with ee|ee|ee
      · exact (ne ee).elim
      · rw [←ee]; exact p.getVert_mem_support _
      · rw [←ee]; exact p.getVert_mem_support _

#print axioms preconnected_of_joined_fragments
#print axioms hamilton_from_path_degrees
/-- A spanning chain of quotient labels or of actual vertices certifies
preconnectivity even if the chain itself repeats labels. -/
theorem preconnected_of_reachable_chain (G : SimpleGraph V) (labels : List V)
    (chain : labels.IsChain G.Reachable) (covers : ∀ x, x∈labels) :
    G.Preconnected := by
  have fromHead : ∀ (u : V) (xs : List V), (u::xs).IsChain G.Reachable →
        ∀ x ∈ (u::xs), G.Reachable u x := by
    intro u xs
    induction xs generalizing u with
    | nil =>
      intro h x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
    | cons v vs ih =>
      intro h x hx
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact SimpleGraph.Reachable.rfl
      · exact edge.trans (ih v tail x hx)
  cases labels with
  | nil =>
    intro x
    have hx := covers x
    simp at hx
  | cons u xs =>
    intro x y
    exact (fromHead u xs chain x (covers x)).symm.trans (fromHead u xs chain y (covers y))

/-- If the explicit matching traversal connects all fragment labels, and
the assembled graph has the certified path degrees, the desired path
really is Hamiltonian. -/
theorem hamilton_of_joined_fragments (G : SimpleGraph V) (Q : SimpleGraph I)
    (label : V → I) {s t : V} (hst : s≠t)
    (within : ∀ x y, label x=label y → G.Reachable x y)
    (links : ∀ i j, Q.Adj i j → ∃ x y, label x=i ∧ label y=j ∧ G.Adj x y)
    (qc : Q.Preconnected)
    (ds : ∀ a b, G.Adj s a → G.Adj s b → a=b)
    (dt : ∀ a b, G.Adj t a → G.Adj t b → a=b)
    (cap : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a=b ∨ a=c ∨ b=c) :
    ∃ p : G.Walk s t, p.IsHamiltonian :=
  hamilton_from_path_degrees hst (preconnected_of_joined_fragments G Q label within links qc) ds dt cap

#print axioms preconnected_of_reachable_chain
#print axioms hamilton_of_joined_fragments
end PetersenFiveSplice

namespace PetersenFiveSplice

/-- Anchor labels denote the actual vertices at which the retained and replacement
path fragments meet. Components may have multiple anchor labels. -/
theorem preconnected_of_fragment_anchors (G : SimpleGraph V) (anchor : I → V)
    (R : I → I → Prop) (route : List I) (chain : route.IsChain R)
    (edge : ∀ a b, R a b → G.Reachable (anchor a) (anchor b))
    (cover : ∀ x, ∃ i ∈ route, G.Reachable x (anchor i)) : G.Preconnected := by
  have step : (route.map anchor).IsChain G.Reachable :=
    (List.isChain_map anchor).2 (chain.imp edge)
  have fromHead : ∀ (u : V) (xs : List V), (u::xs).IsChain G.Reachable →
      ∀ x ∈ (u::xs), G.Reachable u x := by
    intro u xs
    induction xs generalizing u with
    | nil =>
      intro _ x hx
      have e : x = u := List.mem_singleton.mp hx
      subst x
      exact SimpleGraph.Reachable.rfl
    | cons v rest ih =>
      intro hc x hx
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact SimpleGraph.Reachable.rfl
      · exact a.trans (ih v b x hx)
  intro x y
  obtain ⟨i,hi,xi⟩ := cover x
  obtain ⟨j,hj,yj⟩ := cover y
  have hia : anchor i ∈ route.map anchor := List.mem_map.mpr ⟨i,hi,rfl⟩
  have hja : anchor j ∈ route.map anchor := List.mem_map.mpr ⟨j,hj,rfl⟩
  generalize eq : route.map anchor = xs at step hia hja
  cases xs with
  | nil => simp at hia
  | cons u rest =>
    have ri := fromHead u rest step (anchor i) hia
    have rj := fromHead u rest step (anchor j) hja
    exact xi.trans (ri.symm.trans (rj.trans yj.symm))

theorem hamilton_of_fragment_anchors {G : SimpleGraph V} (anchor : I → V)
    (R : I → I → Prop) (route : List I) (chain : route.IsChain R)
    (edge : ∀ a b, R a b → G.Reachable (anchor a) (anchor b))
    (cover : ∀ x, ∃ i ∈ route, G.Reachable x (anchor i))
    [DecidableEq V] {s t : V} (hst : s≠t)
    (ds : ∀ a b, G.Adj s a → G.Adj s b → a=b)
    (dt : ∀ a b, G.Adj t a → G.Adj t b → a=b)
    (cap : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a=b ∨ a=c ∨ b=c) :
    ∃ p : G.Walk s t, p.IsHamiltonian :=
  hamilton_from_path_degrees hst (preconnected_of_fragment_anchors G anchor R route chain edge cover)
    ds dt cap

#print axioms preconnected_of_fragment_anchors
#print axioms hamilton_of_fragment_anchors
end PetersenFiveSplice
