import JumpStarResidues

/-! # Unconditional prime-residue reduction from the counting class -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.AnchorOrder (PrimeQuery Replies returned residue divFour replies_size)
open HasseJump.WeightedCNF (Problem SharpW1 ResiduePlan cliques_hard)

theorem primeJobs_length (x : Input) :
    (primeJobs x).length = if x.1 < 2 then 0 else x.1 := by
  rw [← jobs_length,← primeJobs_val,List.length_map]

theorem primeJobs_param (x : Input) (q : PrimeQuery) (h : q ∈ primeJobs x) :
    divFour.param q = 2*(x.1^2+1) := by
  have mem : q.val ∈ jobs x := by
    rw [← primeJobs_val]
    exact List.mem_map_of_mem (f := Subtype.val) h
  exact jobs_param x q.val mem

theorem residueReduction (M : CostModel) :
    ∃ u v, M.Runs primeJobs u ∧ M.Runs readPrimes v ∧
      PolyIn (fun x => u x + v (x,(primeJobs x).map returned) + csize (primeJobs x) +
        csize ((primeJobs x).map returned)) (fun x => x.2.m+x.1) ∧
      ∀ x, readPrimes (x,(primeJobs x).map returned) = answer x := by
  obtain ⟨⟨u,make,pu⟩,size⟩ := pts_primeJobs (M := M)
  obtain ⟨v,read,pv⟩ := pt_readPrimes (M := M)
  have short : SizePoly fun x => (primeJobs x).map returned :=
    ((PolyIn.const 2).mul size).mono fun x => replies_size _
  have full := PolyIn.comp (f := fun x => (x,(primeJobs x).map returned)) pv
    (SizePoly.ident.pair short)
  have code : PolyIn (fun x : Input => csize x) (fun x => x.2.m+x.1) := by
    obtain ⟨c,e,h⟩ := polyIn_csize_clique
    refine ⟨c,e,fun x => ?_⟩
    have eq : csize x = csize (x.2,x.1) := by
      change csize x.1 + csize x.2 + 1 = csize x.2 + csize x.1 + 1
      rw [Nat.add_comm (csize x.1)]
    exact eq.le.trans (h (x.2,x.1))
  exact ⟨u,v,make,read,PolyIn.comp (f := id) (((pu.add full).add size).add short) code,
    readPrimes_eq⟩

noncomputable def residuePlan (M : CostModel) : ResiduePlan M counts where
  ask := primeJobs
  read := readPrimes
  correct := readPrimes_eq
  bound := id
  calls x := by
    erw [primeJobs_length]
    change (if x.1 < 2 then 0 else x.1) ≤ x.1
    split <;> omega
  deletions x q h := (primeJobs_param x q h).le
  cost := by
    obtain ⟨u,v,make,read,⟨c,e,h⟩,_⟩ := residueReduction M
    exact ⟨u,v,make,read,fun _ => c,e,fun x => (Nat.le_add_right _ _).trans (h x)⟩

theorem sharp_residues (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : ResiduePlan M P, FPTBound P.base fun x => csize ((r.ask x).map returned) := by
  obtain ⟨f⟩ := cliques_hard hP
  let r := (residuePlan M).precompose (f.trans (flipInput M))
  exact ⟨r,r.transcript_size⟩

theorem sharp_of_residues {M : CostModel} (h : FPTComputable M divFour.toParameterized residue)
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value := by
  obtain ⟨r,_⟩ := sharp_residues M P hP
  exact r.fpt h

#check residueReduction
#check sharp_residues
#check sharp_of_residues
#print axioms primeJobs_length
#print axioms primeJobs_param
#print axioms residueReduction
#print axioms residuePlan
#print axioms sharp_residues
#print axioms sharp_of_residues

end JumpStar.Matrix
