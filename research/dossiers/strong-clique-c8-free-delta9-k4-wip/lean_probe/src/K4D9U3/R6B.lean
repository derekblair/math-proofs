module

public import K4D9U3.CertX
public import K4D9U3.PathSpec

/-!
K4D9U3.R6B — Bool part of rule R6 (W-pair C8 + per-Q-vertex spare) for the Δ=9 (4,3) checker (K4D9U3 copy by nu3/mknu.py; native, Neon review pending).
No Mathlib (graph part in K4D9U3.R6).

`recL6` is `recL` with the leaf test strengthened to `wcheck asg && r6all asg wit`.
`r6all`: for every u, nW_u ≤ Σ_{S ∈ adm u} cap6 S, where
  * cap6 S = 1 if the certificate `wit` holds a self-conflict witness for S: two vertex-disjoint Q-paths
    a…x and b…y with 6 vertices in total and a, x, b, y ∈ S (two distinct W-neighbours t, t' of uu u whose
    Q-neighbourhoods contain S would close the C8 t, a…x, t', b…y, t);
  * cap6 S = 1000 if S = 0 (no constraint);
  * else cap6 S = min_{b ∈ S} (9 − |lam b| − deg_Q b) (spare degree of e b).
Soundness (`r6_true`): map each t ∈ N_W(uu u) to an admissible type T ⊆ S_t (`adm_sub`); the fibre of S has
≤ cap6 S elements; so nW_u ≤ |N_W(uu u)| ≤ Σ cap6.
`chkX6`: a CertX tree with extra `.r6` leaves (refuting r6all); every old leaf is reused via `recL6_le`.
`not_hyp_of_cert6`: a passing tree refutes the cell.
-/

@[expose] public section
namespace K4D9U3
open K4D9C3

/-! ### Bool part -/

def walkB (R : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | c, w :: l => R c w && walkB R w l

theorem walkB_ok (R : Nat → Nat → Bool) : ∀ (l : List Nat) (c : Nat), walkB R c l = true → walkOK R c l := by
  intro l
  induction l with
  | nil => intro c _; trivial
  | cons w l ih =>
    intro c h
    simp only [walkB, Bool.and_eq_true] at h
    exact ⟨h.1, ih w h.2⟩

def selfOK (c : Ctx) (S : Nat) : List Nat → List Nat → Bool
  | a :: l, b :: l2 => walkB (adjQ c.cq) a l && walkB (adjQ c.cq) b l2 && decide ((a :: l ++ b :: l2).Nodup) &&
      (a :: l ++ b :: l2).all (fun x => decide (x < c.q)) && (l.length + l2.length == 4) &&
      mem S a && mem S (lastOf a l) && mem S b && mem S (lastOf b l2)
  | _, _ => false

def cntW (asg : List (Nat × Nat)) (q u : Nat) : Nat := ((List.range q).filter fun a => mem (lookup asg a) u).length

def cap6 (c : Ctx) (asg : List (Nat × Nat)) (wit : List (Nat × List Nat × List Nat)) (S : Nat) : Nat :=
  if wit.any (fun w => w.1 == S && selfOK c S w.2.1 w.2.2) then 1
  else if S == 0 then 1000
  else minL (((List.range c.q).filter fun b => mem S b).map fun b => 9 - popc 3 (lookup asg b) - getL c.degQ b)

def r6all (c : Ctx) (asg : List (Nat × Nat)) (wit : List (Nat × List Nat × List Nat)) : Bool :=
  (List.range 3).all fun u => decide (c.m.getD u 0 - cntW asg c.q u ≤ ((c.adm asg u).map (cap6 c asg wit)).sum)

def _root_.K4D9C3.Ctx.recL6 (c : Ctx) (wit : List (Nat × List Nat × List Nat)) : List Nat → List (Nat × Nat) → Bool
  | [], asg => c.wcheck asg && r6all c asg wit
  | a :: rest, asg => (List.range 8).any fun la =>
      popc 3 la + getL c.degQ a ≤ 9 && c.r1 a la a la && asg.all (fun p => c.r1 a la p.1 p.2) &&
        c.recL6 wit rest ((a, la) :: asg)

theorem recL6_le (c : Ctx) (wit : List (Nat × List Nat × List Nat)) : ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    c.recL6 wit rest asg = true → c.recL rest asg = true := by
  intro rest
  induction rest with
  | nil =>
    intro asg h
    unfold Ctx.recL6 at h
    unfold Ctx.recL
    simp only [Bool.and_eq_true] at h
    exact h.1
  | cons a rest ih =>
    intro asg h
    unfold Ctx.recL6 at h
    unfold Ctx.recL
    obtain ⟨la, hla, h⟩ := List.any_eq_true.1 h
    refine List.any_eq_true.2 ⟨la, hla, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩

inductive GX6
  | old (t : GX)
  | r6
  | node (ch : List GX6)

def chkX6 (c : Ctx) (wit : List (Nat × List Nat × List Nat)) : List Nat → List (Nat × Nat) → GX6 → Bool
  | rest, asg, .old t => chkX c rest asg t
  | [], asg, .r6 => !(r6all c asg wit)
  | a :: rest, asg, .node ch =>
      (List.range 8).all fun la => !(cond c a la asg) || capAny c ((a, la) :: asg) ||
        chkX6 c wit rest ((a, la) :: asg) (ch.getD la (.old .skip))
  | _, _, _ => false

theorem recL6_false_of_recL (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (rest : List Nat)
    (asg : List (Nat × Nat)) (h : c.recL rest asg = false) : c.recL6 wit rest asg = false := by
  cases h2 : c.recL6 wit rest asg
  · rfl
  · rw [recL6_le c wit rest asg h2] at h; exact absurd h (by decide)

theorem chkX6_sound (c : Ctx) (wit : List (Nat × List Nat × List Nat)) :
    ∀ (rest : List Nat) (asg : List (Nat × Nat)) (t : GX6),
    invB rest asg = true → chkX6 c wit rest asg t = true → c.recL6 wit rest asg = false := by
  intro rest
  induction rest with
  | nil =>
    intro asg t hinv h
    cases t with
    | old t => exact recL6_false_of_recL c wit [] asg (chkX_sound c [] asg t hinv (by simpa only [chkX6] using h))
    | r6 =>
      unfold Ctx.recL6
      simp only [chkX6, Bool.not_eq_true'] at h
      rw [h, Bool.and_false]
    | node ch => simp [chkX6] at h
  | cons a rest ih =>
    intro asg t hinv h
    cases t with
    | old t =>
      exact recL6_false_of_recL c wit (a :: rest) asg (chkX_sound c (a :: rest) asg t hinv (by simpa only [chkX6] using h))
    | r6 => simp [chkX6] at h
    | node ch =>
      simp only [chkX6, List.all_eq_true] at h
      unfold Ctx.recL6
      rw [List.any_eq_false]
      intro la hla hc
      have h1 := h la hla
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcond, hrec⟩ := hc
      have hcond' : cond c a la asg = true := by
        simp only [cond, Bool.and_eq_true]; exact hcond
      obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
      rw [hcond'] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · have h2 := capAny_sound c rest _ hi h1
        rw [recL6_le c wit rest _ hrec] at h2; exact absurd h2 (by decide)
      · rw [ih _ _ hi h1] at hrec; exact absurd hrec (by decide)

/-- combine step above the cut (recL6 version of `recL_consX`) -/
theorem recL6_consX (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (a : Nat) (rest : List Nat)
    (asg : List (Nat × Nat)) (hinv : invB (a :: rest) asg = true)
    (h : ∀ la, la < 8 → cond c a la asg = false ∨ capAny c ((a, la) :: asg) = true ∨
      c.recL6 wit rest ((a, la) :: asg) = false) : c.recL6 wit (a :: rest) asg = false := by
  unfold Ctx.recL6
  rw [List.any_eq_false]
  intro la hla hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcond, hrec⟩ := hc
  obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
  rcases h la (List.mem_range.1 hla) with h1 | h1 | h1
  · have : cond c a la asg = true := by simp only [cond, Bool.and_eq_true]; exact hcond
    rw [this] at h1; exact absurd h1 (by decide)
  · have h2 := capAny_sound c rest _ hi h1
    rw [recL6_le c wit rest _ hrec] at h2; exact absurd h2 (by decide)
  · rw [h1] at hrec; exact absurd hrec (by decide)

end K4D9U3
end
