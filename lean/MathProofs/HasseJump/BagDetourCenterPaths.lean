import MathProofs.HasseJump.BagDetourCenterSide
import MathProofs.HasseJump.BagDetourSearchPath

/-! # The two centers supply every short restoration path

A walk of at most h−1 edges on one side, followed by the edge to a
separator vertex, contributes at most h−1 internal positions. Join
the two walks there and erase repetitions before testing separation.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {A B S : Area n}
  {a b u x : Fin n} {d h : ℕ} {l r : List (Fin n)}

theorem Short.to_contact (p : Short G A a u d) (e : G u x = true) :
    ∃ l, Route G x a l ∧ l.length ≤ d ∧ ∀ v ∈ l, v ∈ A := by
  induction p with
  | stay _ => exact ⟨[],.edge e,Nat.zero_le _,by simp⟩
  | @step a z u d _ edge q ih =>
    obtain ⟨l,route,size,inside⟩ := ih e
    exact ⟨z :: l,.step edge route,Nat.succ_le_succ size,
      List.forall_mem_cons.mpr ⟨q.start,inside⟩⟩

theorem Short.from_contact (p : Short G A u a d) (e : G x u = true) :
    ∃ l, Route G a x l ∧ l.length ≤ d ∧ ∀ v ∈ l, v ∈ A := by
  induction p generalizing x with
  | stay _ => exact ⟨[],.edge e,Nat.zero_le _,by simp⟩
  | @step u z a d mu edge _ ih =>
    obtain ⟨l,route,size,inside⟩ := @ih u edge
    exact ⟨u :: l,.step e route,Nat.succ_le_succ size,
      List.forall_mem_cons.mpr ⟨mu,inside⟩⟩

theorem Route.via (left : Route G x a l) (right : Route G b x r) :
    Route G b a (l ++ x :: r) := by
  induction left with
  | edge e => exact .step e right
  | step e _ ih => exact .step e ih

/-- The terminals do not depend on which vertex is restored. -/
theorem Side.witnesses (left : Side G A S h) (right : Side G B S h)
    (sym : ∀ v w, G v w = G w v) (ne : S.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, Witnesses (paths G a b) (2*h-1) S := by
  obtain ⟨a,ma,first⟩ := left.center sym ne
  obtain ⟨b,mb,last⟩ := right.center sym ne
  refine ⟨a,ma,b,mb,fun x mx => ?_⟩
  obtain ⟨u,_,p,e⟩ := first x mx
  obtain ⟨v,_,q,f⟩ := last x mx
  obtain ⟨l,rl,sl,ml⟩ := p.to_contact e
  obtain ⟨r,rr,sr,mr⟩ := (q.flip sym).from_contact ((sym x v).trans f)
  obtain ⟨P,ok,size,sub⟩ := (rl.via rr).trim
  refine ⟨P,ok,size.trans ?_,?_⟩
  · have := left.large
    rw [List.length_append,List.length_cons]
    omega
  intro y my mem
  obtain ⟨diff,inS⟩ := mem_erase.mp mem
  rcases List.mem_append.mp (List.mem_toFinset.mp (sub my)) with m | m
  · exact disjoint_left.mp left.away (ml y m) inS
  rcases List.mem_cons.mp m with eq | hit
  · exact diff eq
  exact disjoint_left.mp right.away (mr y hit) inS

/-- The search retains the separator for some fixed terminal pair,
given exact separation and the short-path finder specification. -/
theorem Side.retained (left : Side G A S h) (right : Side G B S h)
    (sym : ∀ v w, G v w = G w v) (ne : S.Nonempty)
    (cut : ∀ a ∈ A, ∀ b ∈ B, Separates (paths G a b) S)
    {find : Fin n → Fin n → Finder n} {test : Fin n → Fin n → Area n → Bool}
    (found : ∀ a b, Finds (paths G a b) (2*h-1) (find a b))
    (exactTest : ∀ a b X, test a b X = true ↔ Separates (paths G a b) X)
    {k : ℕ} (size : S.card ≤ k) :
    ∃ a ∈ A, ∃ b ∈ B, S ∈ kept (find a b) (test a b) k := by
  obtain ⟨a,ma,b,mb,w⟩ := left.witnesses right sym ne
  exact ⟨a,ma,b,mb,(mem_kept (found a b) (exactTest a b)).mpr ⟨size,cut a ma b mb,w⟩⟩

end HasseJump.Frontier.Detour
