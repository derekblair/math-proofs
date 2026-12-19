import MathProofs.ATSPCore.Streaming
import MathProofs.ATSPCore.Flood
import MathProofs.ATSPCore.Optimum

/-! Stream the physical and auxiliary guesses, as well as the subset
splits inside the word recursion. All these evaluations have exactly
the value of their finite-set specifications. -/
noncomputable section
namespace ATSPCore.Stream
open Finset Word
open scoped Classical
variable {α β V I Q : Type}

lemma best_image [DecidableEq β] (X : Finset α) (g : α → β) (f : β → Option ℤ) :
    best (X.image g) f = best X (fun a => f (g a)) := by
  apply ext_cost
  intro c
  simp only [le_best,mem_image]
  exact ⟨fun ⟨_,⟨x,hx,rfl⟩,p⟩ => ⟨x,hx,p⟩,fun ⟨x,hx,p⟩ => ⟨_,⟨x,hx,rfl⟩,p⟩⟩

lemma best_union [DecidableEq β] (X : Finset α) (g : α → Finset β) (f : β → Option ℤ) :
    best (X.biUnion g) f = best X (fun a => best (g a) f) := by
  apply ext_cost
  intro c
  simp only [le_best,mem_biUnion]
  exact ⟨fun ⟨b,⟨a,h,k⟩,p⟩ => ⟨a,h,b,k,p⟩,fun ⟨a,h,b,k,p⟩ => ⟨b,⟨a,h,k⟩,p⟩⟩

def word [Fintype Q] (w : Step V Q) : ℕ → Finset V → Q → Q → Option ℤ
  | 0, S, x, y => if S = ∅ then (if x = y then some 0 else none) else best S (fun v => w x v y)
  | k+1, S, x, y =>
    choose S.toList (S.card/2) fun A =>
      best univ fun z => combine (word w k A x z) (word w k (S \ A) z y)

lemma word_eq [Fintype Q] (w : Step V Q) (k : ℕ) (S : Finset V) (x y : Q) :
    word w k S x y = Word.solve w k S x y := by
  induction k generalizing S x y with
  | zero => rw [word,Word.solve]
  | succ k ih => simp only [word,Word.solve,choose_eq,ih]

variable [Fintype V] [Fintype I]

def visit (S : Finset V) (d s : ℕ) (f : Parts V → Option ℤ) :=
  choose S.toList (d+s) fun X =>
    choose X.toList d fun E =>
      choose (univ \ S).toList d fun T => f ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩

lemma visit_eq (S : Finset V) (d s : ℕ) (f : Parts V → Option ℤ) :
    visit S d s f = best (cutsOf S d s) f := by
  simp only [visit,choose_eq,cutsOf,best_union,best_image]

def linkTest (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V))
    (L : ℕ) (a : Fixed V I) :=
  a.H ⊆ P.R ∧ a.H.card ≤ fixBudget A W L ∧ (∀ i ∈ A, ∃ u ∈ a.H, a.r u = some i) ∧
  ∀ e ∈ W, ∃ v ∈ visible ⟨a.H,P.U⟩ a.r a.t B e.1, a.r v = some e.2

omit [Fintype V] [Fintype I] in
theorem link_test (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V))
    (L : ℕ) (a : Fixed V I) :
    linkTest P A W B L a ↔ Locks P A W B L a.H a.r a.t := by
  simp only [linkTest,visible_iff]
  exact ⟨fun ⟨s,n,p,h⟩ => ⟨s,n,p,h⟩,fun h => ⟨h.sub,h.size,h.paid,h.force⟩⟩

def treeTest (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V)) :=
  W.card ≤ A.card-1 ∧ joins A W ∧ B.card ≤ W.card ∧ Proper P B

omit [Fintype V] in
theorem tree_test (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V)) :
    treeTest P A W B ↔ Branch P A W B := by
  rw [treeTest,joins_iff]
  exact ⟨fun ⟨s,n,p,h⟩ => ⟨s,n,p,h⟩,fun h => ⟨h.small,h.spans,h.few,h.proper⟩⟩

def assign (N : Network V I) (P : Parts V) (A : Finset I) (W : Finset (I × I))
    (B : Finset (V × V)) (L : ℕ) :=
  choices univ (⟨∅,fun _ => none,id⟩ : Fixed V I) putRow (fixBudget A W L) fun a =>
    if linkTest P A W B L a then
      Hungarian.solve P.R P.U (edgeCost N P A a.H a.r a.t)
    else none

lemma assign_eq (N : Network V I) (P : Parts V) (A : Finset I) (W : Finset (I × I))
    (B : Finset (V × V)) (L : ℕ) : assign N P A W B L = priceBranch N P A W B L := by
  simp only [assign,choices_eq,link_test,priceBranch,settings]

def small (α : Type) [Fintype α] (k : ℕ) (f : Finset α → Option ℤ) :=
  choices univ (∅ : Finset α) insert k f

lemma small_eq (α : Type) [Fintype α] (k : ℕ) (f : Finset α → Option ℤ) :
    small α k f = best (smallSets α k) f := by
  rw [small,choices_eq]
  rfl

def pathCost (N : Network V I) (P : Parts V) (B : Finset (V × V)) (k : ℕ) :=
  word (Packing.step N P.sinks B) k P.letters (Packing.beginState P.exits.toList P.letters)
    (Packing.endState P.exits.toList P.letters)

def price (N : Network V I) (S : Finset V) (P : Parts V) (L k : ℕ) :=
  if P.Shape S L then
    subsets (univ : Finset I).toList fun A =>
      small (I × I) (A.card-1) fun W =>
        small (V × V) W.card fun B =>
          if treeTest P A W B then
            combine (assign N P A W B L) (pathCost N P B k)
          else none
  else none

theorem price_eq (N : Network V I) (S : Finset V) (P : Parts V) (L k : ℕ) :
    price N S P L k = priceCut N S P L k := by
  simp only [price,priceCut,tree_test,subsets_eq,small_eq,assign_eq,pathCost,word_eq,Packing.solve]

def optimize (N : Network V I) (S : Finset V) (L : ℕ) :=
  let m := (univ \ S).card
  let h := (L+1)*m
  best (range (m+1)) fun d =>
    best (range (h+1-d)) fun s => visit S d s fun P => price N S P L (levels S L)

theorem optimize_eq (N : Network V I) (S : Finset V) (L : ℕ) :
    optimize N S L = ATSPCore.solve N S L (levels S L) := by
  simp only [optimize,ATSPCore.solve,visit_eq,price_eq]

variable [Nontrivial V] {N : Network V I} {S : Finset V} {w D : V → V → ℤ}
  {E : V → V → Prop} {L : ℕ}

theorem overlay_optimum (hd : starts E S (L+1) = ∅)
    (big : (L+1) * (univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) :
    Minimum w (optimize (N.overlay w S E D) S L) := by
  rw [optimize_eq]
  exact solver_minimum hd big hw

theorem plain_optimum (h : Factors N S w) (hp : 2 * (univ \ S).card ≤ S.card) :
    Minimum w (optimize (N.overlay w S (fun _ _ => False) w) S 0) := by
  rw [optimize_eq]
  exact plain_minimum h hp

end ATSPCore.Stream
