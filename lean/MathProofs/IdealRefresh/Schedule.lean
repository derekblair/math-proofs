import MathProofs.IdealRefresh.Product

/-! # Globally chronological repetitions

One round reads the same site in every copy. The next round can choose
a whole family of local tables using the vector of replies so far.
-/
namespace IdealRefresh
open Finset Function Site

variable {I : Type} [DecidableEq I]

private def pending (s : Site) (S : Finset Site) (u : Finset I) : I → Finset Site := fun i =>
  if i ∈ u then insert s S else S

private theorem batchAux {P : I → Rule} {c : Bool} (s : Site) (S : Finset Site)
    (hs : s ∉ S) (f : I → Table) (hf : ∀ i, P i s (f i))
    (g : (I → Bool) → (I → World) → I → Key)
    (hg : ∀ a, Play P c (clock c s) (fun _ => S) (g a))
    (u : Finset I) (a : I → Bool) (t : ℕ) (ht : t ≤ clock c s) :
    Play P c t (pending s S u)
      (fun w => g (fun i => if i ∈ u then answer s (f i) (w i) else a i) w) := by
  induction u using Finset.induction_on generalizing a t with
  | empty =>
    have e : ∀ {j k : ℕ} {T : I → Finset Site} {h : (I → World) → I → Key},
        Play P c k T h → j ≤ k → Play P c j T h := by
      intro j k T h a le
      cases a with
      | stop v => exact .stop v
      | ask i r b h₁ h₂ h₃ k hk => exact .ask i r b (le.trans h₁) h₂ h₃ k hk
    have hp : pending s S (∅ : Finset I) = fun _ => S := by funext j; simp [pending]
    simpa [hp] using e (hg a) ht
  | @insert i u hi ih =>
    let k := fun b => fun w : I → World =>
      g (fun j => if j ∈ u then answer s (f j) (w j) else update a i b j) w
    have hu : update (pending s S (insert i u)) i
        ((pending s S (insert i u) i).erase s) = pending s S u := by
      funext j
      by_cases h : j = i
      · subst j
        simp [pending, hi, hs]
      · simp [pending, h]
    have hk : ∀ b, Play P c (clock c s)
        (update (pending s S (insert i u)) i ((pending s S (insert i u) i).erase s))
        (k b) := by
      intro b
      rw [hu]
      exact ih (update a i b) _ le_rfl
    have he (w : I → World) :
        (fun j => if j ∈ insert i u then answer s (f j) (w j) else a j) =
        (fun j => if j ∈ u then answer s (f j) (w j)
          else update a i (answer s (f i) (w i)) j) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [hi]
      · simp [h]
    simp only [he]
    exact .ask i s (f i) ht (by simp [pending]) (hf i) k hk

theorem batch [Fintype I] {P : I → Rule} {c : Bool} {t : ℕ}
    (s : Site) (S : Finset Site) (ht : t ≤ clock c s) (hs : s ∉ S)
    (f : I → Table) (hf : ∀ i, P i s (f i))
    (g : (I → Bool) → (I → World) → I → Key)
    (hg : ∀ a, Play P c (clock c s) (fun _ => S) (g a)) :
    Play P c t (fun _ => insert s S) (fun w => g (fun i => answer s (f i) (w i)) w) := by
  have hp : pending s S (univ : Finset I) = fun _ => insert s S := by funext j; simp [pending]
  simpa [hp] using batchAux s S hs f hf g hg univ (fun _ => false) t ht

structure Schedule where
  first : Table
  second : Bool → Table
  third : Bool → Bool → Table
  fourth : Bool → Bool → Bool → Table
  read : Bool → Bool → Bool → Bool → Key

def Schedule.run (p : Schedule) (w : World) : Key :=
  let a := answer start p.first w
  let b := answer left (p.second a) w
  let d := answer right (p.third a b) w
  p.read a b d (answer finish (p.fourth a b d) w)

def Schedule.legal (p : Schedule) (P : Rule) :=
  P start p.first ∧ (∀ a, P left (p.second a)) ∧
  (∀ a b, P right (p.third a b)) ∧ (∀ a b d, P finish (p.fourth a b d))

theorem repeat_schedule [Fintype I] (p : Schedule) (P : Rule)
    (h : p.legal P) (c : Bool) :
    Play (I := I) (fun _ => P) c 0 (fun _ => univ) (fun w i => p.run (w i)) := by
  have full : (univ : Finset Site) = {start, left, right, finish} := rfl
  rw [full]
  let out := fun (a b d e : I → Bool) (_ : I → World) (i : I) =>
    p.read (a i) (b i) (d i) (e i)
  let last := fun (a b d : I → Bool) (w : I → World) =>
    out a b d (fun i => answer finish (p.fourth (a i) (b i) (d i)) (w i)) w
  let third := fun (a b : I → Bool) (w : I → World) =>
    last a b (fun i => answer right (p.third (a i) (b i)) (w i)) w
  let second := fun (a : I → Bool) (w : I → World) =>
    third a (fun i => answer left (p.second (a i)) (w i)) w
  refine batch start {left, right, finish} (Nat.zero_le _) (by decide)
    (fun _ => p.first) (fun _ => h.1) second ?_
  intro a
  refine batch left {right, finish} (by cases c <;> decide) (by decide)
    (fun i => p.second (a i)) (fun _ => h.2.1 _) (third a) ?_
  intro b
  refine batch right {finish} (by cases c <;> decide) (by decide)
    (fun i => p.third (a i) (b i)) (fun _ => h.2.2.1 _ _) (last a b) ?_
  intro d
  refine batch finish ∅ (by cases c <;> decide) (by decide)
    (fun i => p.fourth (a i) (b i) (d i)) (fun _ => h.2.2.2 _ _ _) (out a b d) ?_
  intro e
  exact .stop _

end IdealRefresh
