import MathProofs.HasseJump.AnnotationDomain

/-! # A specific list algorithm generating valid palette data

No arbitrary finite-type numbering occurs in the generator. Its execution
in the abstract cost model is a separate obligation.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
attribute [local instance] rawFintype
variable {k : ℕ}

private def byFin {A : Type} (f : Fin k → A) := (List.finRange k).map f

private theorem atFin {A : Type} (f : Fin k → A) (i : Fin k) (a : A) :
    (byFin f).getD i.val a = f i := by
  have h : i.val < (List.finRange k).length := by simp
  rw [byFin,getD_map _ _ h,List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

private def byBit {A : Type} (f : Bool → A) := [f false,f true]

private theorem atBit {A : Type} (f : Bool → A) (i : Bool) (a : A) :
    (byBit f).getD i.toNat a = f i := by cases i <;> rfl

variable (r : Domain (Report (Fin k))) (p : Domain (Panel (Fin k)))

def assemble : Book :=
  let ids := (r.unique.map r.addr,p.unique.map p.addr)
  let leaves := byFin fun i : Fin k => byBit fun a => byBit fun c => r.addr (atom (i,a,c))
  let cells := p.unique.map fun q => byFin fun i : Fin k => byFin fun j : Fin k => q i j
  let paints := byFin fun i : Fin k => byFin fun j : Fin k =>
    r.unique.map fun s => r.addr (step (Term.recode i j) (fun _ _ => false) s)
  let links := byFin fun i : Fin k => byFin fun j : Fin k =>
    r.unique.map fun s => r.addr (step id (fun u v => decide (u = i ∧ v = j)) s)
  let forks := r.unique.map fun s => r.unique.map fun t =>
    p.unique.map fun u => p.unique.map fun v => r.addr (combine u v s t)
  ((ids,r.addr (blank (Fin k)),r.unique.map pass),(leaves,cells),(paints,links),forks)

theorem assemble_good : Good k (assemble r p) := by
  let l : Labels k := ⟨r.addr,p.addr,r.inj,p.inj⟩
  refine ⟨l,r.codes,p.codes,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact fun s => r.lookup pass s false
  · intro i x
    simp only [flag,triple,assemble,l,atFin,atBit]
  · intro q i j
    simp only [bit,assemble,l,Domain.lookup,atFin]
  · intro i j s
    simp only [triple,assemble,l,atFin,Domain.lookup]
  · intro i j s
    simp only [triple,assemble,l,atFin,Domain.lookup]
  · intro s t u v
    simp only [unite,triple,assemble,l,Domain.lookup]

def generate (k : ℕ) := assemble (reports k) (matrices k)

theorem generate_good (k : ℕ) : Good k (generate k) :=
  assemble_good _ _

theorem exists_good (k : ℕ) : ∃ b, Good k b := ⟨generate k,generate_good k⟩

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
