import MathProofs.DyadicRank.Enumeration

/-! A reverse sweep with a stack of local data. Save at most two
old scalar operands per instruction, even when the target aliases
one or both inputs. No saved register file is required. -/
namespace DyadicRank.Tape
variable {I R : Type} [DecidableEq I] [CommRing R]

inductive Frame (I R : Type) where
  | clear (j : I)
  | add (j a b : I)
  | mul (j a b : I) (x y : R)

def save (x : I → R) (j : I) : Gate I → Frame I R
  | .const _ => .clear j
  | .add a b => .add j a b
  | .mul a b => .mul j a b (x a) (x b)

def forward : Code I → (I → R) → List (Frame I R) → (I → R) × List (Frame I R)
  | [], x, t => (x,t)
  | (j,g) :: ps, x, t =>
    forward ps (Function.update x j (eval g x)) (save x j g :: t)

def restore (u : I → R) : Frame I R → (I → R) × ℕ
  | .clear j => (Function.update u j 0, 0)
  | .add j a b => (bump (bump (Function.update u j 0) a (u j)) b (u j), 3)
  | .mul j a b x y => (bump (bump (Function.update u j 0) a (y*u j)) b (x*u j), 5)

def backward : List (Frame I R) → ((I → R) × ℕ) → ((I → R) × ℕ)
  | [], u => u
  | e :: t, u =>
    let a := restore u.1 e
    backward t (a.1, u.2+a.2)

theorem local_pull (x u : I → R) (j : I) (g : Gate I) :
    restore u (save x j g) = pull g x u j := by cases g <;> rfl

theorem replay (r : I) (ps : Code I) (x : I → R) (t : List (Frame I R)) :
    backward (forward ps x t).2 ((fun i => if i = r then 1 else 0),0) =
      backward t (sweep r ps x) := by
  induction ps generalizing x t with
  | nil => rfl
  | cons c ps ih =>
    obtain ⟨j,g⟩ := c
    rw [forward, ih, backward, local_pull, sweep]

def payload : Frame I R → ℕ
  | .mul _ _ _ _ _ => 2
  | _ => 0

theorem storage (ps : Code I) (x : I → R) (t : List (Frame I R)) :
    let v := forward ps x t
    v.1 = run ps x ∧ v.2.length = ps.length + t.length ∧
    (v.2.map payload).sum ≤ 2*ps.length + (t.map payload).sum := by
  induction ps generalizing x t with
  | nil => simp [run, forward]
  | cons c ps ih =>
    obtain ⟨j,g⟩ := c
    have hp : payload (save x j g) ≤ 2 := by cases g <;> simp [save, payload]
    obtain ⟨ha,hb,hc⟩ := ih (Function.update x j (eval g x)) (save x j g :: t)
    simp only [forward, run, List.length_cons, List.map_cons, List.sum_cons] at *
    exact ⟨ha, by omega, by omega⟩

def stacked (r : I) (ps : Code I) (x : I → R) :=
  let v := forward ps x []
  let a := backward v.2 ((fun i => if i = r then 1 else 0),0)
  (v.1 r, a.1, a.2)

theorem stacked_spec (r : I) (ps : Code I) (x : I → R) :
    (stacked r ps x).1 = run ps x r ∧
    (stacked r ps x).2.1 = (sweep r ps x).1 ∧
    (stacked r ps x).2.2 ≤ 5 * ps.length := by
  simp only [stacked, replay, backward, (storage ps x []).1]
  exact ⟨trivial,trivial,sweep_cost _ _ _⟩

variable {Ω : Type}

theorem stacked_conditioned [Fintype I] (ps : Code (Reg I)) (s : Finset Ω) (tags : Ω → Finset I)
    (he : ∀ z : Reg I → DualNumber R,
      run ps z none = ∑ a ∈ s, ∏ j ∈ tags a, z (input j)) (x : I → R) (i : I) :
    x i * (stacked none ps (load x)).2.1 (input i) =
      ∑ a ∈ s with i ∈ tags a, ∏ j ∈ tags a, x j := by
  rw [(stacked_spec _ _ _).2.1]
  exact conditioned _ _ _ he _ _

end DyadicRank.Tape
