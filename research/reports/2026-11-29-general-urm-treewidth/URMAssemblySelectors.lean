import URMAssemblyTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open Routing
variable {V : Type} [DecidableEq V] {n m j : ℕ}

/-- Each control bit is a comparison against the forward array. The
serializer never queries membership or an inverse edge map. -/
def selectors (es : Fin m → Sym2 V) (e : Sym2 V) : Bus m :=
  fun i => decide (es i = e)

def renderPin (es : Fin m → Sym2 V) : Pin V n m j → PinWord n m j
  | .edge e r => ⟨⟨false,⟨biased n 0,r⟩⟩,selectors es e,zero j⟩
  | .literal x => ⟨x,zero m,zero j⟩
  | .reg i => ⟨⟨false,⟨biased n 0,zero (width m)⟩⟩,zero m,hot i⟩

def renderBlock (es : Fin m → Sym2 V) : Op V n m j → Block n m j
  | .skip e x =>
    let p : PinWord n m j := ⟨⟨false,x⟩,selectors es e,zero j⟩
    ⟨true,false,p,p⟩
  | .mul x y => ⟨false,false,renderPin es x,renderPin es y⟩
  | .alt x y => ⟨false,true,renderPin es x,renderPin es y⟩

variable {E : Finset (Sym2 V)} (f : Fin E.card ≃ ↥E)

def edgeArray (i : Fin E.card) := (f i).val

theorem selectors_eq (e : Sym2 V) :
    selectors (edgeArray f) e = mark (address f e) := by
  funext i
  by_cases h : e ∈ E
  · simp only [selectors,edgeArray,address,dif_pos h,mark,hot]
    apply decide_eq_decide.mpr
    constructor
    · intro eq
      exact f.injective ((Subtype.ext eq : f i = ⟨e,h⟩).trans
        (f.apply_symm_apply ⟨e,h⟩).symm)
    · intro eq
      exact congrArg Subtype.val ((congrArg f eq).trans (f.apply_symm_apply ⟨e,h⟩))
  · have ne : (f i).val ≠ e := fun eq => h (eq ▸ (f i).property)
    simp [selectors,edgeArray,address,h,mark,ne,zero]

theorem renderPin_eq (x : Pin V n E.card j) :
    renderPin (edgeArray f) x = pinWord (address f) x := by
  cases x <;> simp only [renderPin,pinWord,selectors_eq]

theorem renderBlock_eq (op : Op V n E.card j) :
    renderBlock (edgeArray f) op = block (address f) op := by
  cases op <;> simp only [renderBlock,block,selectors_eq,renderPin_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.selectors_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.renderPin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.renderBlock_eq
