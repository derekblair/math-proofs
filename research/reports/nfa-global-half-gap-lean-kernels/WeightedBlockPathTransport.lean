import WeightedBlockWords
import LiteralPathTransport
import ExactShortening

namespace WeightedBlockPathTransport
open WeightedBlockWords LiteralPathTransport LiteralWordRuns GlobalGapShortening GlobalGapWords

private theorem constant_gap_list_eq {Q A : Type*} (ve : List Q) (a b : List A)
    (h : a.length=b.length) : a.flatMap (fun _=>ve)=b.flatMap (fun _=>ve) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.flatMap_cons, ih ys h]

private theorem map_eq_forall₂ {A Q : Type*} (f : A → Q) (xs ys : List A)
    (h : xs.map f=ys.map f) : List.Forall₂ (fun x y => f x=f y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      exact .cons h.1 (ih ys h.2)

private theorem weaken_forall₂ {A : Type*} (p q : A → A → Prop)
    (imp : ∀ x y, p x y → q x y) {xs ys : List A}
    (h : List.Forall₂ p xs ys) : List.Forall₂ q xs ys := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys he hh ih => exact .cons (imp x y he) ih

variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q]

def supportTag (A : Alphabet → Matrix Q Q ℕ) :=
  tag (fun a => Support.ofMatrix (A a))

theorem supportTag_eq (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) :
    supportTag A w = Support.ofMatrix (word A w) := (support_word A w).symm

/-- The marked runs are on flattened literal words, identified with buffered words by
Marking.flatten_pieces. Matching the number of markers suffices. -/
theorem marked_transport (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ a s t, A a s t ≤ 1) (l b v r : List Alphabet)
    (m m' : Marking) (hn : m.rest.length=m'.rest.length)
    (hee : supportTag A b*supportTag A b=supportTag A b)
    (hvv : supportTag A v*supportTag A v=supportTag A v)
    (hev : supportTag A b*supportTag A v=supportTag A v)
    (hve : supportTag A v*supportTag A b=supportTag A v)
    (hlv : supportTag A l*supportTag A v=supportTag A l)
    (hvr : supportTag A v*supportTag A r=supportTag A r)
    (s t : Q) (run : ValidStates A (m.pieces l b v r).flatten s t) :
    ∃ run' : ValidStates A (m'.pieces l b v r).flatten s t,
      observedSeams (m'.pieces l b v r) run'.val =
        observedSeams (m.pieces l b v r) run.val := by
  let f := fun a => Support.ofMatrix (A a)
  have hmap : (m.pieces l b v r).map (tag f)=(m'.pieces l b v r).map (tag f) := by
    rw [Marking.pieces_tags m f l b v r hee hvv hev hve hlv hvr,
        Marking.pieces_tags m' f l b v r hee hvv hev hve hlv hvr]
    unfold Marking.tagPattern
    rw [constant_gap_list_eq [tag f v,tag f b] m.rest m'.rest hn]
  have H := map_eq_forall₂ (tag f) _ _ hmap
  have hs : List.Forall₂ (SameSupport A) (m.pieces l b v r) (m'.pieces l b v r) := by
    apply weaken_forall₂ _ _ _ H
    intro u w h i j
    exact Support.same_ofMatrix ((supportTag_eq A u).symm.trans (h.trans (supportTag_eq A w))) i j
  exact transport_observed A hBool s t run hs

#print axioms supportTag_eq
#print axioms marked_transport
end WeightedBlockPathTransport
