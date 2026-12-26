from pathlib import Path
root=Path(".")
for b in range(32):
 name=f"Q8Block{b:02d}"
 src=[f"import Q8Part{b:02d}","import Mathlib.Tactic.IntervalCases","namespace SidonClique",
      f"theorem q8Block{b:02d} (s : ℕ) (hlo : {b*16} ≤ s) (hhi : s < {(b+1)*16}) :",
      "    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by",
      "  interval_cases s"]
 src += [f"  · exact ⟨q8Cert{i:03d}, q8Check{i:03d}⟩" for i in range(b*16,(b+1)*16)]
 src += [f"#print axioms q8Block{b:02d}","end SidonClique"]
 (root/f"{name}.lean").write_text("\n".join(src)+"\n")
src=[f"import Q8Block{b:02d}" for b in range(32)]
src += ["import Q8Witness","namespace SidonClique","theorem q8AllChecks (s : ℕ) (hs : s < 512) :",
 "    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by",
 "  have h : s/16 < 32 := by omega","  interval_cases h' : s/16"]
src+= [f"  · exact q8Block{b:02d} s (by omega) (by omega)" for b in range(32)]
src += ["theorem exact_q8_24 : (∃ A : Finset ℕ, A.card=24 ∧ (∀ a∈A,a≤79) ∧ PhiFreeNat 8 A) ∧",
 "    (∀ A : Finset ℕ, (∀ a∈A,a≤78) → PhiFreeNat 8 A → A.card<24) :=",
 "  ⟨⟨q8Witness,q8Witness_card,q8Witness_bound,q8Witness_free⟩, no24_general q8AllChecks⟩",
 "end SidonClique","#print axioms SidonClique.q8AllChecks","#print axioms SidonClique.exact_q8_24"]
(root/"Q8Final.lean").write_text("\n".join(src)+"\n")

