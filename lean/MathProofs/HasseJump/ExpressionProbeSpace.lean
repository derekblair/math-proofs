import MathProofs.HasseJump.ExpressionProbeRun
import MathProofs.HasseJump.ExpressionProbeStackTime

/-! # Bounding every visited stack, including the padded final steps -/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset
open Cuts.Numeric (code code_length)
open Profiles (width target)

def Ready (p : Poset) (z : Stack) :=
  ∀ a ∈ z.1, ∃ S T : Finset (Fin p.code.N), a = job S T ∧
    Tests (target false p) S T ∧ T.card ≤ 3 * width false p + 1

def extra (n : ℕ) := 4 * (n+1)^2 + 6

private theorem mask_bound {n : ℕ} (S : Finset (Fin n)) : csize (code S) ≤ (n+1)^2 := by
  have names : ∀ x ∈ code S, x < n := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.isLt
  have size := csize_le_of_entries names
  rw [code_length] at size
  have small := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have := Nat.mul_le_mul_right n small
  nlinarith

private theorem job_bound {n : ℕ} (S T : Finset (Fin n)) :
    csize (job S T) ≤ 2*(n+1)^2+1 := by
  rw [job,csize_prod]
  have := mask_bound S
  have := mask_bound T
  omega

variable {ask : Finder} {f : Service} {p : Poset} {z : Stack}

theorem Ready.step (ok : Correct ask) (impl : Implements f ask) (h : Ready p z) :
    Ready p (tick f p z) ∧ csize (tick f p z) ≤ csize z + extra p.code.N := by
  rcases z with ⟨todo,xs⟩
  rcases todo with _ | ⟨a,rest⟩
  · rw [idle]
    exact ⟨h,Nat.le_add_right _ _⟩
  obtain ⟨S,T,rfl,test,lim⟩ := h a (List.mem_cons_self ..)
  by_cases small : S.card ≤ 1
  · rw [leaf f p S T small]
    refine ⟨fun j m => h j (List.mem_cons_of_mem _ m),?_⟩
    have := csize_append xs (code S)
    simp only [job,csize_prod,csize_cons]
    omega
  have big : 2 ≤ S.card := by omega
  have cut := divide_spec (plan p) (Parts.width_pos p false) (ok p) big test lim
  let d := divide (ask p) S T
  rw [fork impl p big]
  constructor
  · intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨d.left,d.first,rfl,cut.first,cut.small⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨d.right,d.second,rfl,cut.second,cut.short⟩
    exact h j (List.mem_cons_of_mem _ m)
  · change csize (job d.left d.first :: job d.right d.second :: rest,xs) ≤ _
    have := job_bound d.left d.first
    have := job_bound d.right d.second
    simp only [csize_prod,csize_cons,extra]
    omega

theorem Ready.length (h : Ready p z) : (top z).2.length ≤ 3 * width false p + 1 := by
  rcases z with ⟨todo,xs⟩
  rcases todo with _ | ⟨a,rest⟩
  · exact Nat.zero_le _
  obtain ⟨S,T,rfl,_,lim⟩ := h a (List.mem_cons_self ..)
  change (code T).length ≤ _
  rwa [code_length]

theorem ready_seed (p : Poset) : Ready p (seed p) := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine ⟨univ,∅,?_,start _,by simp⟩
  rw [job,Cuts.Numeric.full]
  simp [code,Frontier.Exact.row,Frontier.listing]

theorem reached (ok : Correct ask) (impl : Implements f ask) (p : Poset) (j : ℕ) :
    let s := (tick f p)^[j] (seed p)
    Ready p s ∧ csize s ≤ csize (seed p) + j * extra p.code.N := by
  induction j with
  | zero => exact ⟨ready_seed p,by simp⟩
  | succ j ih =>
    obtain ⟨live,le⟩ := Ready.step ok impl ih.1
    dsimp only
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact ⟨live,le.trans (Nat.add_le_add_right ih.2 _)⟩

def overhead (p : Poset) :=
  csize p + (csize (seed p) + ticks p * extra p.code.N) + 1

theorem bill_le (ok : Correct ask) (impl : Implements f ask) (p : Poset) {j : ℕ}
    (hj : j ≤ ticks p) : bill (p,(tick f p)^[j] (seed p)) ≤
      limit (width false p) + overhead p := by
  obtain ⟨live,size⟩ := reached ok impl p j
  refine Nat.add_le_add (Nat.pow_le_pow_right (by decide) live.length) ?_
  rw [csize_prod,overhead]
  have := Nat.mul_le_mul_right (extra p.code.N) hj
  omega

end HasseJump.Clique.Search.Probe.Numeric
