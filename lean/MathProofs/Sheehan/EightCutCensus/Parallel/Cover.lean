import MathProofs.Sheehan.EightCutCensus.Parallel.Prune

/-!
# Verifying many path covers at once

A column gives membership of an edge or the location of a port. An
inductive reachability test allows successive intermediate vertices.
We use only its sound direction. The degree test counts port occurrences
with multiplicity, including both ends of a singleton path.
-/

namespace Sheehan.EightCutCensus.Parallel

open Finset Multigraph EightCutParity FourCut

def closure (o : Nat) (T : List Edge) (a : Edge → Nat) : Nat → Nat → Nat → Nat
  | 0,x,y =>
    let e := (min x y,max x y)
    if x = y then o else if T.contains e then a e else 0
  | k+1,x,y => closure o T a k x y ||| (closure o T a k x k &&& closure o T a k k y)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {S U : Finset E} {v : Nat → V}
  {i n o m : Nat} {T : List Edge} {a : Edge → Nat}

omit [Fintype V] [DecidableEq E] [Fintype E] in
lemma closure_sound (ht : Represents G U v (select i T a)) {k x y : Nat}
    (h : Reads i (closure o T a k x y)) : (G.toSimpleGraph U).Reachable (v x) (v y) := by
  induction k generalizing x y with
  | zero =>
    simp only [closure] at h
    split at h
    · rename_i hx
      rw [hx]
    split at h
    · rename_i he
      have hm := mem_select.mpr ⟨List.contains_iff_mem.mp he,h⟩
      apply SimpleGraph.Adj.reachable
      apply ht.adj
      rcases le_total x y with hl | hl
      · left
        simpa only [min_eq_left hl,max_eq_right hl] using hm
      · right
        simpa only [min_eq_right hl,max_eq_left hl] using hm
    · exact (reads_zero h).elim
  | succ k ih =>
    rw [closure, reads_or, reads_and] at h
    exact h.elim (fun he => ih he) fun he => (ih he.1).trans (ih he.2)

def linked (n o : Nat) (T : List Edge) (a : Edge → Nat) (p : Nat → Nat) (x : Nat) :=
  someBit (List.range n) fun y => p y &&& closure o T a n x y

def deficits {r : Nat} (o : Nat) (T : List Edge) (a : Edge → Nat)
    (p : Fin r → Nat → Nat) (x : Nat) :=
  exactly o id (((T.filter (inc x)).map a) ++ ((List.finRange r).map fun j => p j x)) 2

def cover (n o : Nat) (T : List Edge) (a : Edge → Nat) {r : Nat}
    (p : Fin r → Nat → Nat) (μ : PerfMatch r) :=
  (everyBit o (List.finRange r) fun j => someBit (List.range n) fun x =>
    p j x &&& linked n o T a (p (μ.mate j)) x) &&&
  (everyBit o (List.range n) fun x =>
    deficits o T a p x &&& someBit (List.finRange r) fun j => linked n o T a (p j) x)

def Locates {r : Nat} (i n : Nat) (p : Fin r → Nat → Nat) (q : Fin r → Nat) :=
  ∀ j x, x < n → (Reads i (p j x) ↔ q j = x)

lemma deficits_sound {r x : Nat} {p : Fin r → Nat → Nat} {q : Fin r → Nat}
    (ho : Reads i o) (hp : Locates i n p q) (hx : x < n)
    (h : Reads i (deficits o T a p x)) : degree (select i T a) x + portMult q x = 2 := by
  have hlen : (select i (List.finRange r) (fun j => p j x)).length = portMult q x := by
    have hd : (select i (List.finRange r) (fun j => p j x)).Nodup :=
      (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hd]
    unfold portMult
    congr 1
    ext j
    simp only [List.mem_toFinset, mem_select, List.mem_finRange, hp j x hx,
      mem_filter, mem_univ, true_and]
  rw [deficits, reads_exactly ho] at h
  rw [← incident, ← hlen]
  simpa only [select, List.filter_append, List.length_append, List.filter_map,
    List.length_map,Function.comp_def,id_eq] using h

omit [Fintype V] in
lemma cover_sound {p : Fin (2*m) → Nat → Nat} {q : Fin (2*m) → Nat}
    {μ : PerfMatch (2*m)} (hf : Frame G S n v) (hi : Function.Injective G.ends)
    (ht : Represents G U v (select i T a)) (hs : simple n T = true)
    (ho : Reads i o) (hp : Locates i n p q) (h : Reads i (cover n o T a p μ)) :
    G.IsPathCover (m := m) (v ∘ q) μ U ∧ ∀ j, q j < n := by
  simp only [cover, linked, reads_and, reads_some, reads_every ho, List.mem_range,
    List.mem_finRange,true_implies] at h
  have hq (j) : q j < n := by
    obtain ⟨x,hx,hmem,_⟩ := h.1 j
    exact ((hp j x hx).mp hmem).symm ▸ hx
  refine ⟨⟨?_,?_,?_⟩,hq⟩
  · intro y
    obtain ⟨x,hx,rfl⟩ := hf.onto y
    have hm : portMult (v ∘ q) (v x) = portMult q x := by
      unfold portMult
      congr 1
      ext j
      simp only [mem_filter, Function.comp_apply, mem_univ, true_and]
      exact ⟨hf.inj (hq j) hx, congrArg v⟩
    rw [hf.degree_eq hi ht (simple_select hs i a) hx, hm]
    exact deficits_sound ho hp hx (h.2 x hx).1
  · intro j
    obtain ⟨x,hx,hmem,y,hy,hmem',hl⟩ := h.1 j
    simp only [Function.comp_apply,(hp j x hx).mp hmem,(hp _ y hy).mp hmem']
    exact closure_sound ht hl
  · intro y
    obtain ⟨x,hx,rfl⟩ := hf.onto y
    obtain ⟨j,_,z,hz,hmem,hl⟩ := (h.2 x hx).2
    refine ⟨j,?_⟩
    rw [Function.comp_apply,(hp j z hz).mp hmem]
    exact closure_sound ht hl

end Sheehan.EightCutCensus.Parallel
