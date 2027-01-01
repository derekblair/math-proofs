import MathProofs.HasseJump.AnnotationBlocks
import MathProofs.HasseJump.AnnotationWords

/-! # Local choices for the report and cardinality tables -/

namespace HasseJump.Clique.Verifier.Counter
open Finset
open scoped Classical
noncomputable section

variable {A B K : Type}

/-- A row records just a verifier report and the number of outgoing
flags set at leaves. A matrix entry never increases the second field. -/
abbrev Row (K : Type) := Script.Report K × ℕ

def choices [Fintype A] (bits : A → List Bool) (val : A → B) : Sheet B :=
  univ.image fun a => (bits a,val a)

theorem choices_correct [Fintype A] (bits : A → List Bool) (val : A → B) {n : ℕ}
    (len : ∀ x, (bits x).length = n) (inj : Function.Injective bits) :
    (Block.literal n (choices bits val)).Correct (choices bits val) := by
  apply Block.literal_correct
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact len x
  · intro y hy z hz eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    have same := inj eq
    rw [same]

def nilRows (K : Type) : Sheet (Row K) :=
  {([],Script.run (Script.empty (K := K)),0)}

theorem nil_correct (K : Type) : (Block.literal 0 (nilRows K)).Correct (nilRows K) := by
  apply Block.literal_correct
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    rfl
  · intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

def leafBits (x : Bool × Bool) := [x.1,x.2]

def leafRows (i : K) : Sheet (Row K) :=
  choices leafBits (fun x => (Script.run (.leaf (i,x.1,x.2)),x.2.toNat))

theorem leaf_correct (i : K) : (Block.literal 2 (leafRows i)).Correct (leafRows i) := by
  unfold leafRows
  refine choices_correct leafBits _ (n := 2) (fun _ => rfl) ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  simp only [leafBits,List.cons.injEq] at eq
  exact Prod.ext eq.1 eq.2.1

theorem cells_injective {ks : List K} (all : ∀ i, i ∈ ks) : Function.Injective (cells ks) := by
  intro p q eq
  unfold cells at eq
  funext i j
  exact same_bits eq (i,j) (List.mem_product.mpr ⟨all i,all j⟩)

variable [DecidableEq K] [Fintype K]

def panels (ks : List K) := choices (cells ks) id

def matrixBlock (ks : List K) : Block (Panel K) :=
  Block.literal (ks.length * ks.length) (panels ks)

theorem matrix_correct {ks : List K} (all : ∀ i, i ∈ ks) :
    (matrixBlock ks).Correct (panels ks) :=
  choices_correct (cells ks) id (fun _ => by simp [cells,List.length_product]) (cells_injective all)

end
end HasseJump.Clique.Verifier.Counter
