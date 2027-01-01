import HasseEnumeration

/-! Number the core types and endpoint pairs by disjoint consecutive
ranges. The nested sum alphabet uses the last index for its active
coordinate at every level. -/
namespace HasseCounting.Exec
open CoMoMRecursiveEvaluator

def one : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

def number : (r : ℕ) → Alphabet r ≃ Fin r
  | 0 => show Empty ≃ Fin 0 from ⟨Empty.elim,Fin.elim0,(fun x => nomatch x),fun x => Fin.elim0 x⟩
  | r+1 => (Equiv.sumCongr (number r) one).trans finSumFinEquiv

def code (h : ℕ) : Index h ≃ Alphabet (types h) :=
  ((Equiv.sumCongr (Equiv.refl (Fin h)) finProdFinEquiv).trans finSumFinEquiv).trans
    (number (types h)).symm

variable {V : Type} [DecidableEq V] [PartialOrder V] [DecidableLT V]

def kind (c : List V) (v : V) := code c.length (index c v)

def accept (c : List V) (i : Slot c) (t : Alphabet (types c.length)) :=
  accepts c i ((code c.length).symm t)

omit [DecidableLT V] [DecidableEq V] [PartialOrder V] in
theorem code_rank (c : List V) (i : Index c.length) :
    number _ (code c.length i) =
      finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv) i) := by
  unfold code
  exact (number _).apply_symm_apply _

theorem accepts_kind (c : List V) :
    (fun i x => accept c i (kind c x) = true) = fits c := by
  funext i x
  simp [accept,kind,accepts_iff]

end HasseCounting.Exec
