import Std

namespace TokushigeSixReduction

abbrev Color := Fin 3
abbrev Col := Fin 6 → Color
abbrev Mark := Col × Color

def hue (ms : List Mark) (r : Fin 6) (c : Color) : Nat :=
  ms.countP (fun p => decide (p.2-p.1 r=c))

theorem hue_append (x y : List Mark) (r : Fin 6) (c : Color) :
    hue (x++y) r c = hue x r c + hue y r c := by
  simp [hue]

theorem hue_perm {x y : List Mark} (h : x.Perm y) (r : Fin 6) (c : Color) :
    hue x r c = hue y r c := by
  unfold hue
  exact h.countP_eq _

def Neutral (xs : List Col) (bs : List Mark) (d : Nat) : Prop :=
  bs.map Prod.fst = xs ∧ xs.length = 3*d ∧
  ∀ (r : Fin 6) (c : Color), hue bs r c=d

def Calibrated (ms : List Mark) (k : Nat) : Prop :=
  hue ms 0 0=k+1 ∧ hue ms 0 1=k ∧ hue ms 0 2=k ∧
  ∀ (r : Fin 6) (c : Color),
    -(r.val : Int) ≤ (hue ms r c : Int)-k ∧
    (hue ms r c : Int)-k ≤ (r.val : Int)+1

def Solves (xs : List Col) : Prop :=
  ∃ (ms : List Mark) (k : Nat), ms.map Prod.fst=xs ∧ xs.length=3*k+1 ∧ Calibrated ms k

theorem perm_markings {x y : List Col} (h : x.Perm y) :
    ∀ (ms : List Mark), ms.map Prod.fst=x →
    ∃ ns : List Mark, ns.map Prod.fst=y ∧ ms.Perm ns := by
  induction h with
  | nil => intro ms hm; exact ⟨ms,hm,List.Perm.refl _⟩
  | cons a h ih =>
    intro ms hm
    cases ms with
    | nil => simp at hm
    | cons m ms =>
      have he := (List.cons.inj hm)
      obtain ⟨ns,hf,hp⟩ := ih ms he.2
      exact ⟨m::ns, by simp only [List.map_cons,hf,he.1], hp.cons m⟩
  | swap a b xs =>
    intro ms hm
    cases ms with
    | nil => simp at hm
    | cons p ms =>
      cases ms with
      | nil => simp at hm
      | cons q ms =>
        have hp := (List.cons.inj hm).1
        have htail := (List.cons.inj hm).2
        have hq := (List.cons.inj htail).1
        have he := (List.cons.inj htail).2
        exact ⟨q::p::ms, by simp only [List.map_cons,hp,hq,he], List.Perm.swap q p ms⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    intro ms hm
    obtain ⟨ns,hf,hp⟩ := ih₁ ms hm
    obtain ⟨os,hg,hq⟩ := ih₂ ns hf
    exact ⟨os,hg,hp.trans hq⟩

theorem solves_perm {x y : List Col} (h : x.Perm y) (hs : Solves x) : Solves y := by
  obtain ⟨ms,k,hf,hn,hgood⟩ := hs
  obtain ⟨ns,hmap,hperm⟩ := perm_markings h ms hf
  refine ⟨ns,k,hmap,h.length_eq.symm.trans hn,?_⟩
  unfold Calibrated at *
  refine ⟨(hue_perm hperm _ _).symm.trans hgood.1,
          (hue_perm hperm _ _).symm.trans hgood.2.1,
          (hue_perm hperm _ _).symm.trans hgood.2.2.1,?_⟩
  intro r c
  rw [←hue_perm hperm r c]
  exact hgood.2.2.2 r c

theorem prepend_neutral {b s : List Col} (ms : List Mark) (d : Nat)
    (hb : Neutral b ms d) (hs : Solves s) : Solves (b++s) := by
  obtain ⟨hm, hl, hcnt⟩ := hb
  obtain ⟨ns,k,hn,hsz,hgood⟩ := hs
  refine ⟨ms++ns, k+d, by simp [hm,hn], ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · unfold Calibrated at *
    refine ⟨?_,?_,?_,?_⟩
    · rw [hue_append,hcnt,hgood.1]; omega
    · rw [hue_append,hcnt,hgood.2.1]; omega
    · rw [hue_append,hcnt,hgood.2.2.1]; omega
    · intro r c
      have hg := hgood.2.2.2 r c
      rw [hue_append,hcnt]
      omega

/-- A machine-checked semantic reduction. The combinatorial neutral-block
existence certificate and the bounded solving theorem are explicit hypotheses. -/
theorem lift_from_bounded (cap : Nat)
    (small : ∀ xs : List Col, xs.length%3=1 → xs.length≤cap → Solves xs)
    (peel : ∀ xs : List Col, xs.length%3=1 → cap<xs.length →
      ∃ (b s : List Col) (bs : List Mark) (d : Nat),
        (b++s).Perm xs ∧ 0<d ∧ Neutral b bs d) :
    ∀ xs : List Col, xs.length%3=1 → Solves xs := by
  have claim : ∀ n, ∀ xs : List Col, xs.length=n → xs.length%3=1 → Solves xs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs hn hm
      by_cases h : xs.length≤cap
      · exact small xs hm h
      · obtain ⟨b,s,bs,d,hp,hd,hb⟩ := peel xs hm (by omega)
        have hl := hp.length_eq
        have hb' := hb.2.1
        simp only [List.length_append] at hl
        have hr : s.length < n := by omega
        have hrs : s.length%3=1 := by omega
        exact solves_perm hp (prepend_neutral bs d hb (ih s.length hr s rfl hrs))
  intro xs h
  exact claim xs.length xs rfl h

#print axioms lift_from_bounded

/-- Cap 94 is a partial computer-assisted result. This specialization does
not discharge either the neutral-block premise or bounded solvability. -/
theorem lift_from_94
    (small : ∀ xs : List Col, xs.length%3=1 → xs.length≤94 → Solves xs)
    (peel : ∀ xs : List Col, xs.length%3=1 → 94<xs.length →
      ∃ (b s : List Col) (bs : List Mark) (d : Nat),
        (b++s).Perm xs ∧ 0<d ∧ Neutral b bs d) :
    ∀ xs : List Col, xs.length%3=1 → Solves xs :=
  lift_from_bounded 94 small peel

#print axioms lift_from_94
/-- Cap 91 is a partial computer-assisted result. This specialization does
not discharge either the neutral-block premise or bounded solvability. -/
theorem lift_from_91
    (small : ∀ xs : List Col, xs.length%3=1 → xs.length≤91 → Solves xs)
    (peel : ∀ xs : List Col, xs.length%3=1 → 91<xs.length →
      ∃ (b s : List Col) (bs : List Mark) (d : Nat),
        (b++s).Perm xs ∧ 0<d ∧ Neutral b bs d) :
    ∀ xs : List Col, xs.length%3=1 → Solves xs :=
  lift_from_bounded 91 small peel

#print axioms lift_from_91
/-- Cap 88 is a partial computer-assisted result. This specialization does
not discharge either the neutral-block premise or bounded solvability. -/
theorem lift_from_88
    (small : ∀ xs : List Col, xs.length%3=1 → xs.length≤88 → Solves xs)
    (peel : ∀ xs : List Col, xs.length%3=1 → 88<xs.length →
      ∃ (b s : List Col) (bs : List Mark) (d : Nat),
        (b++s).Perm xs ∧ 0<d ∧ Neutral b bs d) :
    ∀ xs : List Col, xs.length%3=1 → Solves xs :=
  lift_from_bounded 88 small peel

#print axioms lift_from_88
end TokushigeSixReduction
