import MathProofs.FranklTwelve.Pairs

/-!
# Checked shares for pairs of triples

The supports are Table I rows 4, 18 and 17, in that order. We choose uniform
weights on each support and allow a negative share at an outside triple.
The staircase pays for those losses. No tabulated minima are used.
-/

namespace FranklHeightSix.VZ

open Finset Poonen VaughanCert BM11Cert

variable {F : Finset (Finset ℕ)} {h : ℕ}

/-- Size restrictions for each successive pair of triples. -/
def clash (m a b u : ℕ) : Bool :=
  ((a == 4 || b == 4) && u == 5) ||
    (a == 3 && b == 3 && ((m != 5 && u == 5) || (m == 6 && u == 4)))

def Clear (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ D ∈ F, clash m A.card D.card (A ∪ D).card = false

namespace Row

variable (r : Row)

def blocked (k : ℕ) : List ℕ :=
  r.order.filter fun x => r.gens.any fun a =>
    clash r.m (k + r.size x) (r.size a) (k + r.size (Nat.lor x a))

def trial (k tp tn : ℕ) (xs extra : List ℕ) : Bool :=
  r.splitCheck k 3 tp tn xs (r.blocked k ++ extra) []

variable {r} {k tp tn : ℕ} {B : Finset ℕ}

theorem Cube.trial (c : r.Cube F k B) (v : r.Valid) (hc : Counterexample h F)
    (clear : Clear r.m F) {xs extra : List ℕ}
    (four : ∀ x ∈ xs, k + r.size x = 4)
    (test : r.trial k tp tn xs extra = true) (hban : ∀ x ∈ extra, x ∉ B) :
    (tp : ℤ) - tn ≤ r.share k B := by
  refine c.split v (fun _ ha => hc.three_le_card ha) (xs := xs) ?_ _ _ test ?_ (by simp)
  · intro x hx hxB y hy hyB
    obtain ⟨f, -, hf, hun⟩ := c.realization
    have h := clear _ (hf x hxB).1 _ (hf y hyB).1
    rw [(hf x hxB).2, (hf y hyB).2, hun x hxB y hyB, (hf _ (c.unions x hxB y hyB)).2,
      four x hx] at h
    have hh := (List.mem_filter.mp hy).2
    rw [four x hx] at hh
    simp [clash] at h
    simp [pattern, h] at hh
  · intro x hx hxB
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, ha, bad⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      obtain ⟨D, hd, A, ha', hD, hA, hu⟩ := c.withGen x hxB a ha
      have h := clear A ha' D hd
      rw [hD, hA, hu] at h
      exact Bool.false_ne_true (h.symm.trans bad)
    · exact hban _ hx hxB

end Row

abbrev meetOne : Row := {row33 with inside := 4, outside := 1, gens := [7, 25, 31]}
abbrev meetTwo : Row := {row32 with inside := 4, outside := 1, gens := [7, 11, 15]}
abbrev apart : Row := {row29 with gens := [7, 56, 63]}

theorem vOne : meetOne.Valid := ⟨valid33.count, valid33.order, by decide⟩
theorem vTwo : meetTwo.Valid := ⟨valid32.count, valid32.order, by decide⟩
theorem vApart : apart.Valid := ⟨valid29.count, valid29.order, by decide⟩

private theorem tOne0 : meetOne.trial 0 0 0 [] [] = true := rfl
private theorem tOne1 : meetOne.trial 1 0 0 [7, 25] [] = true := rfl
private theorem tOne2 : meetOne.trial 2 0 0 [] [] = true := rfl
private theorem tOne3 : meetOne.trial 3 0 0 [1, 2, 4, 8, 16] [0] = true := rfl
private theorem tOneNeg : meetOne.trial 3 0 14 [1, 2, 4, 8, 16] [] = true := rfl
private theorem tOne4 : meetOne.trial 4 9 0 [0] [] = true := rfl
private theorem tOne5 : meetOne.trial 5 10 0 [] [] = true := rfl
private theorem tOne6 : meetOne.trial 6 21 0 [] [] = true := rfl
private theorem tOne7 : meetOne.trial 7 27 0 [] [] = true := rfl

private theorem tTwo0 : meetTwo.trial 0 0 0 [] [] = true := rfl
private theorem tTwo1 : meetTwo.trial 1 0 0 [] [] = true := rfl
private theorem tTwo2 : meetTwo.trial 2 0 0 [] [] = true := rfl
private theorem tTwo3 : meetTwo.trial 3 0 0 [1, 2, 4, 8] [0] = true := rfl
private theorem tTwoNeg : meetTwo.trial 3 0 6 [1, 2, 4, 8] [] = true := rfl
private theorem tTwo4 : meetTwo.trial 4 0 0 [0] [] = true := rfl
private theorem tTwo5 : meetTwo.trial 5 0 0 [] [] = true := rfl
private theorem tTwo6 : meetTwo.trial 6 16 0 [] [] = true := rfl
private theorem tTwo7 : meetTwo.trial 7 18 0 [] [] = true := rfl
private theorem tTwo8 : meetTwo.trial 8 20 0 [] [] = true := rfl

private theorem tApart0 : apart.trial 0 0 0 [] [] = true := rfl
private theorem tApart1 : apart.trial 1 0 0 [] [] = true := rfl
private theorem tApart2 : apart.trial 2 0 0 [9, 10, 12, 17, 18, 20, 33, 34, 36] [] = true := rfl
private theorem tApart3 : apart.trial 3 0 0 [1, 2, 4, 8, 16, 32] [0] = true := rfl
private theorem tApartNeg : apart.trial 3 0 6 [1, 2, 4, 8, 16, 32] [] = true := rfl
private theorem tApart4 : apart.trial 4 0 0 [0] [] = true := rfl
private theorem tApart5 : apart.trial 5 12 0 [] [] = true := rfl
private theorem tApart6 : apart.trial 6 20 0 [] [] = true := rfl

/-- The third level may lose weight only when the base itself occurs. -/
def Lower (r : Row) (price : ℕ → ℤ) (loss : ℤ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ k ≤ 12 - r.m, ∀ B, r.Cube F k B →
    price k ≤ r.share k B ∨ (k = 3 ∧ 0 ∈ B ∧ price k ≤ r.share k B + loss)

def priceOne (k : ℕ) : ℤ :=
  if 7 ≤ k then 27 else if 6 ≤ k then 21 else if 5 ≤ k then 10 else if 4 ≤ k then 9 else 0

theorem lowerOne (hc : Counterexample h F) (clear : Clear 5 F) :
    Lower meetOne priceOne 14 F := by
  intro k hk B c
  change k ≤ 7 at hk
  interval_cases k
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne0 (by simp))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne1 (by simp))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne2 (by simp))
  · by_cases h0 : 0 ∈ B
    · right
      refine ⟨rfl, h0, ?_⟩
      have hl := c.trial vOne hc clear (by decide) tOneNeg (by simp)
      change (0 : ℤ) ≤ _ + 14
      omega
    · exact Or.inl (c.trial vOne hc clear (by decide) tOne3 (by simpa))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne4 (by simp))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne5 (by simp))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne6 (by simp))
  · exact Or.inl (c.trial vOne hc clear (by decide) tOne7 (by simp))

def priceTwo (k : ℕ) : ℤ :=
  if 8 ≤ k then 20 else if 7 ≤ k then 18 else if 6 ≤ k then 16 else 0

theorem lowerTwo (hc : Counterexample h F) (clear : Clear 4 F) :
    Lower meetTwo priceTwo 6 F := by
  intro k hk B c
  change k ≤ 8 at hk
  interval_cases k
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo0 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo1 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo2 (by simp))
  · by_cases h0 : 0 ∈ B
    · right
      refine ⟨rfl, h0, ?_⟩
      have hl := c.trial vTwo hc clear (by decide) tTwoNeg (by simp)
      change (0 : ℤ) ≤ _ + 6
      omega
    · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo3 (by simpa))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo4 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo5 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo6 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo7 (by simp))
  · exact Or.inl (c.trial vTwo hc clear (by decide) tTwo8 (by simp))

def priceApart (k : ℕ) : ℤ :=
  if 6 ≤ k then 20 else if 5 ≤ k then 12 else 0

theorem lowerApart (hc : Counterexample h F) (clear : Clear 6 F) :
    Lower apart priceApart 6 F := by
  intro k hk B c
  change k ≤ 6 at hk
  interval_cases k
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart0 (by simp))
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart1 (by simp))
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart2 (by simp))
  · by_cases h0 : 0 ∈ B
    · right
      refine ⟨rfl, h0, ?_⟩
      have hl := c.trial vApart hc clear (by decide) tApartNeg (by simp)
      change (0 : ℤ) ≤ _ + 6
      omega
    · exact Or.inl (c.trial vApart hc clear (by decide) tApart3 (by simpa))
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart4 (by simp))
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart5 (by simp))
  · exact Or.inl (c.trial vApart hc clear (by decide) tApart6 (by simp))

end FranklHeightSix.VZ
