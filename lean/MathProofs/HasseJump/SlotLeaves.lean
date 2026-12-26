import MathProofs.HasseJump.Selection
import Mathlib.Data.Fintype.Sum

/-! # Private leaves at prescribed incoming or outgoing slots

The owner map may repeat a slot. A feasible selection can use at most
one of its leaves, and only when no old arc already occupies that slot.
The label witness extends independently at all leaves.
-/

namespace HasseJump.Clique.Slots
open Finset

variable {V W : Type}

def incident (S : V → V → Bool) (d : Bool) (x y : V) :=
  if d then S x y else S y x

def Free (S : V → V → Bool) (q : V × Bool) : Prop :=
  ∀ y, incident S q.2 q.1 y = false

def old (T : V ⊕ W → V ⊕ W → Bool) (x y : V) := T (.inl x) (.inl y)

def chosen (owner : W → V × Bool) (T : V ⊕ W → V ⊕ W → Bool) (w : W) :=
  incident T (owner w).2 (.inl (owner w).1) (.inr w)

private def UniqueEnd (S : V → V → Bool) : Prop :=
  ∀ d x y z, incident S d x y = true → incident S d x z = true → y = z

private theorem one_iff {S : V → V → Bool} : UniqueEnd S ↔ OutOk S ∧ InOk S := by
  constructor
  · exact fun h => ⟨h true,h false⟩
  · rintro ⟨out,inc⟩ d
    cases d
    · exact inc
    · exact out

variable [DecidableEq V]

/-- True means that the arc goes from the owner to the leaf. -/
def attach (owner : W → V × Bool) (S : V → V → Bool) (J : W → Bool) :
    V ⊕ W → V ⊕ W → Bool
  | .inl x, .inl y => S x y
  | .inl x, .inr w => decide (owner w = (x,true)) && J w
  | .inr w, .inl x => decide (owner w = (x,false)) && J w
  | .inr _, .inr _ => false

variable {owner : W → V × Bool} {C S : V → V → Bool} {J : W → Bool}

private theorem original (d : Bool) (x y : V) :
    incident (attach owner S J) d (.inl x) (.inl y) = incident S d x y := by
  cases d <;> rfl

private theorem pendant {d : Bool} {x : V} {w : W} :
    incident (attach owner S J) d (.inl x) (.inr w) = true ↔
      owner w = (x,d) ∧ J w = true := by
  cases d <;> simp [incident,attach]

private theorem leaf_end {d : Bool} {w : W} {z : V ⊕ W}
    (e : incident (attach owner S J) d (.inr w) z = true) :
    z = .inl (owner w).1 := by
  cases z with
  | inl x =>
    have back : incident (attach owner S J) (!d) (.inl x) (.inr w) = true := by
      cases d <;> exact e
    rw [(pendant.mp back).1]
  | inr u => cases d <;> simp [incident,attach] at e

private theorem degrees :
    UniqueEnd (attach owner S J) ↔ UniqueEnd S ∧ (∀ w, J w = true → Free S (owner w)) ∧
      Set.InjOn owner {w | J w = true} := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro d x y z a b
      exact Sum.inl.inj (h d (.inl x) (.inl y) (.inl z)
        (by rwa [original]) (by rwa [original]))
    · intro w j y
      apply Bool.eq_false_iff.mpr
      intro e
      have bad := h (owner w).2 (.inl (owner w).1) (.inl y) (.inr w)
        (by rwa [original]) (pendant.mpr ⟨rfl,j⟩)
      cases bad
    · intro w j u k eq
      exact Sum.inr.inj (h (owner u).2 (.inl (owner u).1) (.inr w) (.inr u)
        (pendant.mpr ⟨eq,j⟩) (pendant.mpr ⟨rfl,k⟩))
  · rintro ⟨h,free,inj⟩
    have clash {d : Bool} {x y : V} {w : W}
        (a : incident (attach owner S J) d (.inl x) (.inl y) = true)
        (b : incident (attach owner S J) d (.inl x) (.inr w) = true) : False := by
      obtain ⟨eq,j⟩ := pendant.mp b
      have off := free w j
      rw [eq] at off
      rw [original] at a
      exact Bool.eq_false_iff.mp (off y) a
    intro d x y z a b
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        cases z with
        | inl z =>
          rw [original] at a b
          exact congrArg Sum.inl (h d x y z a b)
        | inr w => exact (clash a b).elim
      | inr w =>
        cases z with
        | inl z => exact (clash b a).elim
        | inr u =>
          obtain ⟨ew,j⟩ := pendant.mp a
          obtain ⟨eu,k⟩ := pendant.mp b
          exact congrArg Sum.inr (@inj w j u k (ew.trans eu.symm))
    | inr w => exact (leaf_end a).trans (leaf_end b).symm

def extend (owner : W → V × Bool) (J : W → Bool) (f : V → ℕ) : V ⊕ W → ℕ
  | .inl x => f x + 1
  | .inr w => f (owner w).1 + (if J w then 1 else if (owner w).2 then 2 else 0)

theorem extend_label {f : V → ℕ} (h : LabelOk C S f) (owner : W → V × Bool) (J : W → Bool) :
    LabelOk (attach owner C (fun _ => true)) (attach owner S J) (extend owner J f) := by
  rintro (x|w) (y|u) e
  · obtain ⟨same,lt⟩ := h x y e
    exact ⟨fun a => congrArg (· + 1) (same a),fun a => Nat.succ_lt_succ (lt a)⟩
  · have eq : owner u = (x,true) := by simpa [attach] using e
    cases j : J u <;> simp [attach,extend,eq,j]
  · have eq : owner w = (y,false) := by simpa [attach] using e
    cases j : J w <;> simp [attach,extend,eq,j]
  · cases e

theorem feasible_attach :
    Feasible (attach owner C (fun _ => true)) (attach owner S J) ↔
      Feasible C S ∧ (∀ w, J w = true → Free S (owner w)) ∧
        Set.InjOn owner {w | J w = true} := by
  constructor
  · rintro ⟨sub,out,inc,f,lab⟩
    obtain ⟨h,free,inj⟩ := degrees.mp (one_iff.mpr ⟨out,inc⟩)
    obtain ⟨a,b⟩ := one_iff.mp h
    exact ⟨⟨fun x y => sub (.inl x) (.inl y),a,b,fun x => f (.inl x),
      fun x y => lab (.inl x) (.inl y)⟩,free,inj⟩
  · rintro ⟨⟨sub,out,inc,f,lab⟩,free,inj⟩
    obtain ⟨a,b⟩ := one_iff.mp ((degrees (owner := owner) (J := J) (S := S)).mpr
      ⟨one_iff.mpr ⟨out,inc⟩,free,inj⟩)
    refine ⟨?_,a,b,extend owner J f,extend_label lab owner J⟩
    rintro (x|w) (y|u) e
    · exact sub x y e
    · simp [attach] at e ⊢
      exact e.1
    · simp [attach] at e ⊢
      exact e.1
    · cases e

theorem old_attach (owner : W → V × Bool) (S : V → V → Bool) (J : W → Bool) :
    old (attach owner S J) = S := rfl

theorem chosen_attach (owner : W → V × Bool) (S : V → V → Bool) (J : W → Bool) :
    chosen owner (attach owner S J) = J := by
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [chosen,pendant]
  exact and_iff_right rfl

variable {T : V ⊕ W → V ⊕ W → Bool}

theorem reassemble (h : Feasible (attach owner C (fun _ => true)) T) :
    attach owner (old T) (chosen owner T) = T := by
  have side (d : Bool) (x : V) (w : W) :
      incident (attach owner (old T) (chosen owner T)) d (.inl x) (.inr w) =
        incident T d (.inl x) (.inr w) := by
    apply Bool.eq_iff_iff.mpr
    rw [pendant,chosen]
    constructor
    · rintro ⟨eq,j⟩
      rw [eq] at j
      exact j
    · intro e
      have a : incident (attach owner C (fun _ => true)) d (.inl x) (.inr w) = true := by
        cases d
        · exact h.1 (.inr w) (.inl x) e
        · exact h.1 (.inl x) (.inr w) e
      have eq := (pendant.mp a).1
      exact ⟨eq,by rw [eq]; exact e⟩
  funext x y
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr w => exact side true x w
  | inr w =>
    cases y with
    | inl y => exact side false y w
    | inr u =>
      symm
      exact Bool.eq_false_iff.mpr fun e => Bool.noConfusion (h.1 (.inr w) (.inr u) e)

theorem representation (h : Feasible (attach owner C (fun _ => true)) T) :
    attach owner S J = T ↔ S = old T ∧ J = chosen owner T := by
  constructor
  · rintro rfl
    exact ⟨rfl,(chosen_attach owner S J).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact reassemble h

/-- The degree shift is the number of chosen leaves, even without the
degree hypotheses on the original relation or the choices. -/
theorem card_attach [Fintype V] [Fintype W] (owner : W → V × Bool)
    (S : V → V → Bool) (J : W → Bool) :
    cardRel (attach owner S J) = cardRel S + (univ.filter fun w => J w = true).card := by
  classical
  let keep (p : V × V) : (V ⊕ W) × (V ⊕ W) := (.inl p.1,.inl p.2)
  let twig (w : W) : (V ⊕ W) × (V ⊕ W) :=
    if (owner w).2 then (.inl (owner w).1,.inr w) else (.inr w,.inl (owner w).1)
  let leaves := univ.filter fun w => J w = true
  have ki : Function.Injective keep := by
    rintro ⟨x,y⟩ ⟨a,b⟩ eq
    simpa [keep] using eq
  have ti : Function.Injective twig := by
    intro w u eq
    cases dw : (owner w).2 <;> cases du : (owner u).2 <;>
      simp only [twig,dw,du,Bool.false_eq_true,ite_false,ite_true] at eq
    · exact Sum.inr.inj (congrArg Prod.fst eq)
    · cases congrArg Prod.fst eq
    · cases congrArg Prod.fst eq
    · exact Sum.inr.inj (congrArg Prod.snd eq)
  have dis : Disjoint ((arcsOf S).image keep) (leaves.image twig) := by
    apply disjoint_left.mpr
    intro p a b
    obtain ⟨q,_,rfl⟩ := mem_image.mp a
    obtain ⟨w,_,eq⟩ := mem_image.mp b
    cases d : (owner w).2 <;> simp [twig,keep,d] at eq
  have parts : arcsOf (attach owner S J) =
      (arcsOf S).image keep ∪ leaves.image twig := by
    apply Finset.Subset.antisymm
    · rintro ⟨a,b⟩ h
      rcases a with x | w <;> rcases b with y | u
      · exact mem_union_left _ (mem_image.mpr
          ⟨(x,y),by simpa only [mem_arcsOf,attach] using h,rfl⟩)
      · have e : owner u = (x,true) ∧ J u = true := by
          simpa [attach] using mem_arcsOf.mp h
        exact mem_union_right _ (mem_image.mpr
          ⟨u,mem_filter.mpr ⟨mem_univ _,e.2⟩,by simp [twig,e.1]⟩)
      · have e : owner w = (y,false) ∧ J w = true := by
          simpa [attach] using mem_arcsOf.mp h
        exact mem_union_right _ (mem_image.mpr
          ⟨w,mem_filter.mpr ⟨mem_univ _,e.2⟩,by simp [twig,e.1]⟩)
      · exact (Bool.noConfusion (mem_arcsOf.mp h))
    · intro p hp
      rcases mem_union.mp hp with a | b
      · obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp a
        change (Sum.inl x,Sum.inl y) ∈ arcsOf (attach owner S J)
        simpa only [mem_arcsOf,attach] using e
      · obtain ⟨w,e,rfl⟩ := mem_image.mp b
        have j := (mem_filter.mp e).2
        rcases eq : owner w with ⟨x,d⟩
        cases d <;> simp [twig,eq,mem_arcsOf,attach,j]
  unfold cardRel
  rw [parts,card_union_of_disjoint dis,card_image_of_injective _ ki,
    card_image_of_injective _ ti]

end HasseJump.Clique.Slots
