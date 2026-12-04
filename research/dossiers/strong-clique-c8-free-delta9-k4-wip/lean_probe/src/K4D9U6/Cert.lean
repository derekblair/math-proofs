module

public import K4D9U6.Check

/-!
K4D9U6.Cert — certificate checker for the gen43 labelling search (K4D9C6.Check43b `recL`), with a proved soundness theorem
(K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Core Lean only.
A certificate is the labelling tree: at each Q-vertex one child per label (16), `.skip` where `cond` fails; at a complete
labelling a cheap reason instead of evaluating `wcheck`:
* `.cap u`: #{a : u ∈ lam a} > cap_u (R4).
* `.r2 u a b`: u still needs a W-neighbour (n_u − k_u > 0), ab is a C[Q]-edge with u ∉ lam a ∪ lam b, and a, b are both
  singleton-bad for u (in `bmask`), so no admissible S exists (R2).
* `.full`: fallback, the kernel evaluates `wcheck`.
`chk_sound`: chk c rest asg t = true → c.recL rest asg = false. Hence `check43 … = false` from a certificate.
-/

@[expose] public section
namespace K4D9U6
open K4D9C6

deriving instance DecidableEq for Ctx

inductive GC
  | skip
  | cap (u : Nat)
  | r2 (u a b : Nat)
  | full
  | node (ch : List GC)

def cntU (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : Nat :=
  ((List.range c.q).filter fun a => mem (lookup asg a) u).length

def cond (c : Ctx) (a la : Nat) (asg : List (Nat × Nat)) : Bool :=
  popc 6 la + getL c.degQ a ≤ 9 && c.r1 a la a la && asg.all (fun p => c.r1 a la p.1 p.2)

def r2ok (c : Ctx) (asg : List (Nat × Nat)) (u a b : Nat) : Bool :=
  decide (u < 6) && decide (c.m.getD u 0 - cntU c asg u > 0) && c.cq.contains (a, b) &&
    !mem (lookup asg a) u && !mem (lookup asg b) u && mem (c.bmask asg u) a && mem (c.bmask asg u) b

def chk (c : Ctx) : List Nat → List (Nat × Nat) → GC → Bool
  | [], asg, .cap u => decide (u < 6) && decide (cntU c asg u > capU c.F u)
  | [], asg, .r2 u a b => r2ok c asg u a b
  | [], asg, .full => !c.wcheck asg
  | a :: rest, asg, .node ch =>
      (List.range 64).all fun la => !(cond c a la asg) || chk c rest ((a, la) :: asg) (ch.getD la .skip)
  | _, _, _ => false

theorem mem_iff_testBit (S i : Nat) : mem S i = S.testBit i := by
  unfold mem
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  cases h : S / 2 ^ i % 2 == 1 <;> simp_all

theorem and_ne_zero {S B i : Nat} (hS : mem S i = true) (hB : mem B i = true) : (S &&& B == 0) = false := by
  rw [mem_iff_testBit] at hS hB
  cases h : S &&& B == 0
  · rfl
  · have e : S &&& B = 0 := by simpa using h
    have := Nat.testBit_and S B i
    rw [e, hS, hB] at this
    simp at this

theorem adm_nil (c : Ctx) (asg : List (Nat × Nat)) (u a b : Nat) (he : (a, b) ∈ c.cq)
    (ha : mem (lookup asg a) u = false) (hb : mem (lookup asg b) u = false)
    (hBa : mem (c.bmask asg u) a = true) (hBb : mem (c.bmask asg u) b = true) : c.adm asg u = [] := by
  unfold Ctx.adm
  simp only
  rw [List.filter_eq_nil_iff]
  intro S _ hP
  simp only [Bool.and_eq_true] at hP
  obtain ⟨⟨⟨hSB, _⟩, hcov⟩, _⟩ := hP
  unfold Ctx.coverOK at hcov
  have := List.all_eq_true.1 hcov (a, b) he
  simp only [ha, hb, Bool.false_or] at this
  rcases Bool.or_eq_true_iff.1 this with h | h
  · rw [and_ne_zero h hBa] at hSB; exact absurd hSB (by decide)
  · rw [and_ne_zero h hBb] at hSB; exact absurd hSB (by decide)

theorem wcheck_cap (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 6) (h : cntU c asg u > capU c.F u) :
    c.wcheck asg = false := by
  unfold Ctx.wcheck
  dsimp only
  rw [if_pos]
  exact List.any_eq_true.2 ⟨u, List.mem_range.2 hu, decide_eq_true h⟩

theorem wcheck_r2 (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 6)
    (hn : c.m.getD u 0 - cntU c asg u > 0) (hA : c.adm asg u = []) : c.wcheck asg = false := by
  unfold Ctx.wcheck
  dsimp only
  split
  · rfl
  · rw [if_pos]
    refine List.any_eq_true.2 ⟨u, List.mem_range.2 hu, ?_⟩
    simp only [cntU] at hn
    simp only [hA]
    simpa using hn

theorem chk_sound (c : Ctx) : ∀ (rest : List Nat) (asg : List (Nat × Nat)) (t : GC),
    chk c rest asg t = true → c.recL rest asg = false := by
  intro rest
  induction rest with
  | nil =>
    intro asg t h
    unfold Ctx.recL
    cases t with
    | cap u =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact wcheck_cap c asg u h.1 h.2
    | r2 u a b =>
      simp only [chk, r2ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨hu, hn⟩, he⟩, ha⟩, hb⟩, hBa⟩, hBb⟩ := h
      exact wcheck_r2 c asg u hu hn (adm_nil c asg u a b (List.contains_iff_mem.1 he) ha hb hBa hBb)
    | full => simpa [chk] using h
    | skip => simp [chk] at h
    | node ch => simp [chk] at h
  | cons a rest ih =>
    intro asg t h
    cases t with
    | node ch =>
      simp only [chk, List.all_eq_true] at h
      unfold Ctx.recL
      rw [List.any_eq_false]
      intro la hla hc
      have h1 := h la hla
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcond, hrec⟩ := hc
      have hcond' : cond c a la asg = true := by
        simp only [cond, Bool.and_eq_true]; exact hcond
      rw [hcond'] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      rw [ih _ _ h1] at hrec
      exact absurd hrec (by decide)
    | skip => simp [chk] at h
    | cap _ => simp [chk] at h
    | r2 _ _ _ => simp [chk] at h
    | full => simp [chk] at h

theorem check43_of_cert (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (c : Ctx) (ord : List Nat) (t : GC)
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (ht : chk c ord [] t = true) : check43 q cq F m = false := by
  unfold check43
  simp only [hc, ho]
  exact chk_sound c ord [] t ht

theorem recL_cons (c : Ctx) (a : Nat) (rest : List Nat) (asg : List (Nat × Nat))
    (h : ∀ la, la < 64 → cond c a la asg = false ∨ c.recL rest ((a, la) :: asg) = false) :
    c.recL (a :: rest) asg = false := by
  unfold Ctx.recL
  rw [List.any_eq_false]
  intro la hla hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcond, hrec⟩ := hc
  rcases h la (List.mem_range.1 hla) with h1 | h1
  · have : cond c a la asg = true := by simp only [cond, Bool.and_eq_true]; exact hcond
    rw [this] at h1; exact absurd h1 (by decide)
  · rw [h1] at hrec; exact absurd hrec (by decide)

theorem check43_of_rec (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (c : Ctx) (ord : List Nat)
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (h : c.recL ord [] = false) : check43 q cq F m = false := by
  unfold check43
  simp only [hc, ho]
  exact h

end K4D9U6
end
