import HasseOutputTrace
import HasseRecovery

/-! A sufficient, finite-program obligation for the original target.
The interface takes the unary counter and comparison bits produced
by the header scan. Its step allowance includes padding to be
discarded. Both scans and the halt transition are charged here. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT Turing StateTransition

variable {K L : Type} [DecidableEq K] (entry : L) (p : Body K L)

def Realizes (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ (I : Input) (k : ℕ), hasCoverAtMost I k → ∃ n pad,
    Trace (framed entry p) (some (.body entry)) (start I) (some .trim) (finish I pad) n ∧
    n+pad ≤ f k*((encodeInput I).length+1)^d

variable [Fintype K] [Fintype L]

def device : TM2ComputableAux Bool Bool where
  tm := {
    K := Port K
    k₀ := .source
    k₁ := .output
    Γ := fun _ => Bool
    Λ := Label L
    main := .header
    σ := Option Bool
    initialState := none
    m := fun i => compile (framed entry p i) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem init_eq (l : List Bool) :
    initList (device entry p).tm l =
      (cfg (some Label.header) (slots l [] [] []) : Config (Port K) (Label L)) := by
  unfold initList cfg
  congr 1
  funext k
  change Port K at k
  cases k <;> simp [device,slots]
  rfl

theorem halt_eq (l : List Bool) :
    haltList (device entry p).tm l =
      (cfg none (slots [] [] [] l) : Config (Port K) (Label L)) := by
  unfold haltList cfg
  congr 1
  funext k
  change Port K at k
  cases k <;> simp [device,slots]
  rfl

/-- The header and output scans are linear. They only raise a constant
degree bound, and never raise a positive degree. -/
theorem protocol_time_max (I : Input) (n pad f d : ℕ)
    (h : n+pad ≤ f*((encodeInput I).length+1)^d) :
    (encodeCount (count I)).length+1+pad+(n+(I.n+1)) ≤
      (f+2)*((encodeInput I).length+1)^(max 1 d) := by
  let b := (encodeInput I).length+1
  have a : b ≤ b^(max 1 d) := Nat.le_self_pow (by omega) _
  have c := h.trans (Nat.mul_le_mul_left f
    (Nat.pow_le_pow_right (show 0 < b by unfold b; omega) (le_max_right 1 d)))
  have e := output_length I
  have g : b = I.n+1+I.n*I.n+1 := by unfold b; rw [input_length]
  change _ ≤ (f+2)*b^(max 1 d)
  rw [Nat.add_mul]
  change n+pad ≤ f*b^(max 1 d) at c
  omega

theorem protocol_time (I : Input) (n pad f d : ℕ)
    (h : n+pad ≤ f*((encodeInput I).length+1)^d) :
    (encodeCount (count I)).length+1+pad+(n+(I.n+1)) ≤
      (f+2)*((encodeInput I).length+1)^(d+1) :=
  (protocol_time_max I n pad f d h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

theorem boolean_of_body {f : ℕ → ℕ} {d : ℕ}
    (hf : Nat.Primrec f) (h : Realizes entry p f d) : BooleanTime (max 1 d) := by
  refine ⟨device entry p,fun _ => ⟨Equiv.refl Bool⟩,
    (fun k => f k+2),plus hf (Nat.Primrec.const 2),?_⟩
  intro I k hit
  obtain ⟨n,pad,tr,b⟩ := h I k hit
  have e := (wrap entry p I pad n tr).steps
  have input : (encodeInput I).map (device entry p).inputAlphabet.symm = encodeInput I :=
    List.map_id _
  have out : (encodeCount (count I)).map (device entry p).outputAlphabet.symm =
      encodeCount (count I) := List.map_id _
  rw [input,out]
  refine ⟨⟨⟨_,?_⟩,protocol_time_max I n pad (f k) d b⟩⟩
  erw [Option.map_some,init_eq entry p,halt_eq entry p]
  exact e

theorem machine_of_body {f : ℕ → ℕ} {d : ℕ}
    (hf : Nat.Primrec f) (h : Realizes entry p f d) : FiniteAlphabetFPT :=
  (boolean_of_body entry p hf h).finite

end HasseCounting.Stack
