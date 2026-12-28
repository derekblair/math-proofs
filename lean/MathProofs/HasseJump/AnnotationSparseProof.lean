import MathProofs.HasseJump.AnnotationSparseLayer

/-! # Each finite layer decodes to precisely the set of semantic extensions -/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

variable {G F : Type → Type} {o : Ops G} {a : Transitions F} {d : Reader G F}

private theorem empty_mark (I : Type) (p : Empty → Prop) :
    (emptyGraph I).mark p = emptyGraph (I × Prop) := by
  have e : (fun x : Empty => ((emptyGraph I).color x,p x)) =
      (emptyGraph (I × Prop)).color := funext fun x => Empty.elim x
  exact congrArg (fun c => Graph.mk c (emptyGraph I).edge) e

private theorem one_mark {I : Type} (i : I) (p : Unit → Prop) :
    (oneGraph i).mark p = oneGraph (i,p ()) := by
  have e : (fun x : Unit => ((oneGraph i).color x,p x)) = (oneGraph (i,p ())).color := by
    funext x
    cases x
    rfl
  exact congrArg (fun c => Graph.mk c (oneGraph i).edge) e

theorem Correct.lift (h : Correct o a d) : Correct o.lift a.layer (extend d) := by
  constructor
  · intro K I _ e
    letI := o.eq (K × Bool)
    refine Prod.ext (ground_correct.empty e) ?_
    apply Set.ext
    intro u
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      refine ⟨fun _ => False,?_⟩
      change a.view ((emptyGraph I).mark (fun _ => False)) = d (markKey e) (o.start none)
      rw [empty_mark,h.empty]
    · rintro ⟨p,rfl⟩
      refine ⟨_,mem_image_of_mem _ (mem_univ false),?_⟩
      change d (markKey e) (o.start none) = a.view ((emptyGraph I).mark p)
      rw [empty_mark,h.empty]
  · intro K I _ e i
    letI := o.eq (K × Bool)
    refine Prod.ext (ground_correct.one e i) ?_
    apply Set.ext
    intro u
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      refine ⟨fun _ => b = true,?_⟩
      exact (congrArg (fun z => a.view z) (one_mark (e i) (fun _ => b = true))).trans
        (h.one (markKey e) (i,b)).symm
    · rintro ⟨p,rfl⟩
      classical
      refine ⟨_,mem_image_of_mem _ (mem_univ (decide (p ()))),?_⟩
      change d (markKey e) (o.start (some (i,decide (p ())))) =
        a.view ((oneGraph (e i)).mark p)
      rw [one_mark,h.one]
      simp only [markKey,decide_eq_true_eq]
  · intro K I _ e s t
    letI := o.eq (K × Bool)
    refine Prod.ext (Raw.read_mix e s.1 t.1) ?_
    apply Set.ext
    intro u
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp m
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(h.mix (markKey e) x y).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      have pair : (x,y) ∈ s.2 ×ˢ t.2 := mem_product.mpr ⟨hx,hy⟩
      exact ⟨_,mem_image_of_mem _ pair,h.mix (markKey e) x y⟩
  · intro K L I J _ _ e k f r g b hf hr s
    letI := o.eq (L × Bool)
    refine Prod.ext (Raw.read_change e k f r g b hf hr s.1) ?_
    have step (x : G (K × Bool)) := h.change (markKey e) (markKey k)
      (fun i => (f i.1,i.2)) (fun z i j => r z i.1 j.1)
      (fun i => (g i.1,i.2)) (fun z i j => b z i.1 j.1)
      (fun i => Prod.ext (hf i.1) rfl) (fun z i j => hr z i.1 j.1) x
    apply Set.ext
    intro u
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact ⟨_,⟨x,hx,rfl⟩,(step x).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,mem_image_of_mem _ hx,step x⟩

theorem engine_correct : Correct engine machine decode :=
  ground_correct.lift.lift.lift.lift

end HasseJump.Clique.Verifier.Sparse
