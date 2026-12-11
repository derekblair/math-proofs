import Mathlib

set_option linter.deprecated false
namespace URMCohort
open Relation

variable {V : Type*}

def Arc (e : V × V) (x y : V) : Prop :=
  (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1)

def Add (R : V → V → Prop) (e : V × V) (x y : V) := R x y ∨ Arc e x y

def Graph (R : V → V → Prop) (es : List (V × V)) (x y : V) :=
  R x y ∨ ∃ e ∈ es, Arc e x y

def Conn (R : V → V → Prop) := ReflTransGen R

theorem mono {R S : V → V → Prop} (h : ∀ {x y}, R x y → S x y)
    {x y : V} (p : Conn R x y) : Conn S x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h e)

theorem symmConn {R : V → V → Prop} (h : Symmetric R) : Symmetric (Conn R) := by
  intro x y p
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (h e)).trans ih

theorem graphSymm {R : V → V → Prop} (h : Symmetric R) (es : List (V × V)) :
    Symmetric (Graph R es) := by
  intro x y hxy
  rcases hxy with hxy | ⟨e, he, hh | hh⟩
  · exact Or.inl (h hxy)
  · exact Or.inr ⟨e, he, Or.inr ⟨hh.2, hh.1⟩⟩
  · exact Or.inr ⟨e, he, Or.inl ⟨hh.2, hh.1⟩⟩

/-- Adding an edge joining two previously different components cannot create
new connectivity inside any already identified coarser component. -/
theorem noNewInside {R S : V → V → Prop} (_hR : Symmetric R)
    (hRS : ∀ {x y}, R x y → S x y)
    (hS : Symmetric S) {x y : V} {e : V × V}
    (hxy : Conn S x y) (he : ¬ Conn S e.1 e.2)
    (p : Conn (Add R e) x y) : Conn R x y := by
  classical
  have side : ∀ a b, ¬ Conn S x a → ¬ Conn S x b →
      (e = (a,b) ∨ e = (b,a)) → Conn R x y := by
    intro a b ha hb hab
    clear he
    have aux : ∀ {z}, Conn (Add R e) x z → Conn R x z := by
      intro z pp
      induction pp with
      | refl => exact .refl
      | @tail u v _ edge ih =>
        rcases edge with hr | arc
        · exact ih.tail hr
        have hx := mono hRS ih
        rcases hab with rfl | rfl <;> rcases arc with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
          simp at hu <;> subst u
        all_goals first | exact (ha hx).elim | exact (hb hx).elim
    exact aux p
  by_cases h1 : Conn S x e.1
  · have h2 : ¬ Conn S x e.2 := fun h => he ((symmConn hS h1).trans h)
    have aux : ∀ {z}, Conn (Add R e) x z →
        (Conn R x z ∨ (Conn R x e.1 ∧ Conn R e.2 z)) := by
      intro z pp
      induction pp with
      | refl => exact Or.inl .refl
      | @tail u v _ edge ih =>
        rcases edge with hr | hh
        · rcases ih with ih | ⟨hxa, hbz⟩
          · exact Or.inl (ih.tail hr)
          · exact Or.inr ⟨hxa, hbz.tail hr⟩
        · rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases ih with ih | ⟨hxa,_⟩
            · exact Or.inr ⟨ih,.refl⟩
            · exact Or.inr ⟨hxa,.refl⟩
          · rcases ih with ih | ⟨hxa,_⟩
            · exact (h2 (mono hRS ih)).elim
            · exact Or.inl hxa
    rcases aux p with hp | ⟨_, hy⟩
    · exact hp
    · exact (h2 (hxy.trans (symmConn hS (mono hRS hy)))).elim
  · by_cases h2 : Conn S x e.2
    · have ht : ¬ Conn S e.2 e.1 := fun h => he (symmConn hS h)
      have rev : ∀ {z}, Conn (Add R e) x z →
          (Conn R x z ∨ (Conn R x e.2 ∧ Conn R e.1 z)) := by
        intro z pp
        induction pp with
        | refl => exact Or.inl .refl
        | @tail u v _ edge ih =>
          rcases edge with hr | hh
          · rcases ih with ih | ⟨hx, hy⟩
            · exact Or.inl (ih.tail hr)
            · exact Or.inr ⟨hx, hy.tail hr⟩
          · rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · rcases ih with ih | ⟨hx,_⟩
              · exact (h1 (mono hRS ih)).elim
              · exact Or.inl hx
            · rcases ih with ih | ⟨hx,_⟩
              · exact Or.inr ⟨ih,.refl⟩
              · exact Or.inr ⟨hx,.refl⟩
      rcases rev p with hp | ⟨_, hy⟩
      · exact hp
      · exact (h1 (hxy.trans (symmConn hS (mono hRS hy)))).elim
    · exact side e.1 e.2 h1 h2 (Or.inl rfl)

def Except (R : V → V → Prop) (es : List (V × V)) (f : V × V) (x y : V) :=
  R x y ∨ ∃ e ∈ es, e ≠ f ∧ Arc e x y

theorem exceptSymm {R : V → V → Prop} (h : Symmetric R) (es : List (V × V))
    (f : V × V) : Symmetric (Except R es f) := by
  intro x y hxy
  rcases hxy with hxy | ⟨e, he, ne, hh | hh⟩
  · exact Or.inl (h hxy)
  · exact Or.inr ⟨e, he, ne, Or.inr ⟨hh.2, hh.1⟩⟩
  · exact Or.inr ⟨e, he, ne, Or.inl ⟨hh.2, hh.1⟩⟩

def Kept (R : V → V → Prop) (es : List (V × V)) : Prop :=
  ∀ pre e post, es = pre ++ e :: post → ¬ Conn (Graph R pre) e.1 e.2

def Bridges (R : V → V → Prop) (es : List (V × V)) : Prop :=
  ∀ e ∈ es, ¬ Conn (Except R es e) e.1 e.2

theorem keptAppend {R : V → V → Prop} {es : List (V × V)} {e : V × V}
    (h : Kept R (es ++ [e])) : Kept R es :=
  fun pre f post hsplit => h pre f (post ++ [e]) (by simp [hsplit])

theorem keptLast {R : V → V → Prop} {es : List (V × V)} {e : V × V}
    (h : Kept R (es ++ [e])) : ¬ Conn (Graph R es) e.1 e.2 :=
  h es e [] rfl

theorem allBridges_of_kept {R : V → V → Prop} (hR : Symmetric R)
    (es : List (V × V)) (h : Kept R es) : Bridges R es := by
  induction es using List.reverseRecOn with
  | nil => simp [Bridges]
  | append_singleton es e ih =>
    have hk := keptLast h
    have hi := ih (keptAppend h)
    intro f hf pp
    rcases List.mem_append.mp hf with hf | hf
    · have hbase : Conn (Graph R es) f.1 f.2 :=
        .single (Or.inr ⟨f,hf,Or.inl ⟨rfl,rfl⟩⟩)
      apply hi f hf
      have hsub : ∀ {x y}, Except R es f x y → Graph R es x y := by
        intro x y hxy
        rcases hxy with hr | ⟨g,hg,_,ha⟩
        · exact Or.inl hr
        · exact Or.inr ⟨g,hg,ha⟩
      have hadd : ∀ {x y}, Except R (es ++ [e]) f x y → Add (Except R es f) e x y := by
        intro x y hxy
        rcases hxy with hr | ⟨g,hg,ng,ha⟩
        · exact Or.inl (Or.inl hr)
        · rcases List.mem_append.mp hg with hg | hg
          · exact Or.inl (Or.inr ⟨g,hg,ng,ha⟩)
          · obtain rfl : g = e := by simpa using hg
            exact Or.inr ha
      exact noNewInside (exceptSymm hR es f) hsub (graphSymm hR es) hbase hk (mono hadd pp)
    · obtain rfl : f = e := by simpa using hf
      apply hk
      apply mono (fun h => ?_) pp
      rcases h with hr | ⟨g,hg,ng,ha⟩
      · exact Or.inl hr
      · rcases List.mem_append.mp hg with hg | hg
        · exact Or.inr ⟨g,hg,ha⟩
        · exact (ng (by simpa using hg)).elim

/-- Occurrence-level equivalence. The no-duplicates hypothesis keeps
the edge keyed by its pair distinct from every other occurrence. -/
theorem kept_iff_bridges {R : V → V → Prop} (hR : Symmetric R)
    (es : List (V × V)) (hn : es.Nodup) : Kept R es ↔ Bridges R es := by
  refine ⟨allBridges_of_kept hR es, ?_⟩
  intro hb pre e post hsplit pp
  subst es
  have hae : e ∈ pre ++ e :: post := List.mem_append_right _ (by simp)
  have hnot : e ∉ pre := by
    have hh := List.nodup_append'.mp hn
    exact fun he => hh.2.2 he (by simp)
  apply hb e hae
  apply mono (fun h => ?_) pp
  rcases h with hr | ⟨f,hf,ha⟩
  · exact Or.inl hr
  · exact Or.inr ⟨f,List.mem_append_left _ hf,fun eq => hnot (eq ▸ hf),ha⟩

#print axioms noNewInside
#print axioms kept_iff_bridges
end URMCohort
