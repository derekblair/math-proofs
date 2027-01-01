import HasseRows

/-! Label each occurrence of a type by a distinct vertex. Length
transport changes the alphabet but preserves both slot and index. -/
namespace HasseCounting
open TypeWordLabeling

variable {K A B T : Type}

def shift {u : K → List A} {v : K → List B}
    (h : ∀ i, (u i).length = (v i).length) : Spot u ≃ Spot v :=
  Equiv.sigmaCongrRight fun i => finCongr (h i)

def paint (w : K → List T) (f : Spot w → A) (i : K) :=
  List.ofFn fun j => f ⟨i,j⟩

theorem paint_length (w : K → List T) (f : Spot w → A) (i : K) :
    (paint w f i).length = (w i).length := List.length_ofFn

theorem painted (w : K → List T) (f : Spot w → A) :
    letter (paint w f) = f ∘ shift (paint_length w f) := by
  funext p
  simp [letter,paint]
  rfl

theorem paint_injective (w : K → List T) :
    Function.Injective (paint (A := A) w) := by
  intro f g e
  funext p
  obtain ⟨i,j⟩ := p
  exact congrFun (List.ofFn_injective (congrFun e i)) j

def typedBy (kind : A → T) (f : K → List A) (i : K) := (f i).map kind

theorem typed_length (kind : A → T) (f : K → List A) (i : K) :
    (typedBy kind f i).length = (f i).length := List.length_map _

theorem typed_letter (kind : A → T) (f : K → List A) :
    letter (typedBy kind f) = kind ∘ letter f ∘ shift (typed_length kind f) := by
  funext p
  simp [letter,typedBy]
  rfl

theorem repaint (kind : A → T) (f : K → List A) :
    paint (typedBy kind f) (letter f ∘ shift (typed_length kind f)) = f := by
  funext i
  apply List.ext_get
  · rw [paint_length,typed_length]
  · intro j h h'
    simp [paint]
    rfl

def Labeled (kind : A → T) (w : K → List T) :=
  {f : K → List A // Function.Bijective (letter f) ∧ typedBy kind f = w}

def label (kind : A → T) (w : K → List T)
    (e : Respecting (letter w) kind) : Labeled kind w := by
  refine ⟨paint w e.val,?_,?_⟩
  · rw [painted]
    exact e.val.bijective.comp (Equiv.bijective _)
  · funext i
    unfold typedBy paint
    rw [List.map_ofFn]
    have h : (fun j : Fin (w i).length => kind (e.val ⟨i,j⟩)) = (w i).get :=
      funext fun j => e.property ⟨i,j⟩
    exact (congrArg List.ofFn h).trans (List.ofFn_get _)

noncomputable def labelsEquiv (kind : A → T) (w : K → List T) :
    Respecting (letter w) kind ≃ Labeled kind w := by
  apply Equiv.ofBijective (label kind w)
  constructor
  · intro e d h
    exact Subtype.ext (Equiv.ext (congrFun (paint_injective w (congrArg Subtype.val h))))
  · rintro ⟨f,h,rfl⟩
    let e := (shift (typed_length kind f)).trans (Equiv.ofBijective _ h)
    refine ⟨⟨e,?_⟩,Subtype.ext (repaint kind f)⟩
    exact fun p => (congrFun (typed_letter kind f) p).symm

end HasseCounting
