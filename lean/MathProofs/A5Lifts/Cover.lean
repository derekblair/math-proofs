import MathProofs.A5Lifts.Walk

/-!
# Prefix certificates for the short-cycle search

At each node we inspect all sixty possible next labels. A row entry is either
a literal cycle already present, or an element that conjugates the prefix to
a named child while fixing all earlier labels. The unexplored suffix is arbitrary.
-/
namespace A5Lifts
open EGLinearC3

def Short (B : BaseKind) (c : Labels B) : Prop :=
  HasSimpleCycle (lift B c).Adj 4 ∨ HasSimpleCycle (lift B c).Adj 8 ∨
    HasSimpleCycle (lift B c).Adj 16

def twist {B : BaseKind} (g : A) (c : Labels B) : Labels B :=
  fun i => g * c i * g⁻¹

@[simp] theorem twist_one {B : BaseKind} (c : Labels B) : twist 1 c = c := by
  funext i
  simp [twist]

theorem twist_mul {B : BaseKind} (g h : A) (c : Labels B) :
    twist g (twist h c) = twist (g * h) c := by
  funext i
  simp [twist, mul_assoc]

theorem twist_edge {B : BaseKind} (c : Labels B) (g : A) (u v : Fin B.numVerts) :
    gaugedVoltage B (twist g c) u v = g * gaugedVoltage B c u v * g⁻¹ := by
  unfold gaugedVoltage
  split
  · cases B.chordIdxFin u v <;> simp [twist]
  · cases B.chordIdxFin v u <;> simp [twist, mul_assoc]

theorem twist_cycle {B : BaseKind} {c : Labels B} (g : A) {n : ℕ}
    (h : HasSimpleCycle (lift B c).Adj n) : HasSimpleCycle (lift B (twist g c)).Adj n := by
  refine h.of_inj_hom (fun v => (v.1, v.2 * g⁻¹)) ?_ ?_
  · intro x y e
    exact Prod.ext (Prod.mk.inj e).1 (mul_right_cancel (Prod.mk.inj e).2)
  · rintro x y ⟨ha, he⟩
    refine ⟨ha, ?_⟩
    change y.2 * g⁻¹ = x.2 * g⁻¹ * gaugedVoltage B (twist g c) x.1 y.1
    rw [he, twist_edge]
    group

theorem twist_short {B : BaseKind} {c : Labels B} (g : A) (h : Short B c) :
    Short B (twist g c) := by
  rcases h with h | h | h
  · exact .inl (twist_cycle g h)
  · exact .inr (.inl (twist_cycle g h))
  · exact .inr (.inr (twist_cycle g h))

def Covered (B : BaseKind) (rs : List (List ℕ)) (xs : List ℕ) : Prop :=
  ∀ c : Labels B, Agrees c xs → Short B c ∨ ∃ r ∈ rs, ∃ g : A, c = twist g (labels B r)

theorem covered_end {B : BaseKind} {rs : List (List ℕ)} {xs : List ℕ}
    (h : xs ∈ rs) (hl : xs.length = B.numChords) : Covered B rs xs := by
  intro c hc
  refine Or.inr ⟨xs, h, 1, ?_⟩
  rw [twist_one]
  exact funext fun i => hc i (hl.symm ▸ i.isLt)

theorem agrees_snoc {B : BaseKind} {xs : List ℕ} {c : Labels B} {a : ℕ}
    (h : Agrees c xs) (hl : xs.length < B.numChords)
    (ha : c ⟨xs.length, hl⟩ = elem a) : Agrees c (xs ++ [a]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | eq
  · rw [h i lt]
    simp [labels, List.getElem?_append_left lt]
  · have e : i = ⟨xs.length, hl⟩ := Fin.ext eq
    rw [e, ha]
    simp [labels]

def conjCode (g a : ℕ) := mul (mul g a) (rev g)

theorem elem_conj {g a : ℕ} (hg : g < 60) (ha : a < 60) :
    elem (conjCode g a) = elem g * elem a * (elem g)⁻¹ := by
  rw [conjCode, elem_mul (mul_lt hg ha) (rev_lt hg), elem_mul hg ha, elem_rev hg]

def fixes (g : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => (x < 60) && (conjCode g x == x)

theorem agrees_twist {B : BaseKind} {xs : List ℕ} {c : Labels B} {g : ℕ}
    (hc : Agrees c xs) (hg : g < 60) (h : fixes g xs = true) : Agrees (twist (elem g) c) xs := by
  intro i hi
  have hh := List.all_eq_true.mp h _ (List.getElem_mem hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  rw [twist, hc i hi]
  simp only [labels, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [← elem_conj hg hh.1, hh.2]

def checkEntry (B : BaseKind) (xs ys : List ℕ) (a z : ℕ) : Bool :=
  if z < 60 then fixes z xs && ys.contains (conjCode z a)
  else
    let n := z % 64
    (n == 4 || n == 8 || n == 16) && checkWalk B (xs ++ [a]) n (z / 64)

def checkRow (B : BaseKind) (xs ys cert : List ℕ) : Bool :=
  every 60 fun a => checkEntry B xs ys a (cert[a]?.getD 60)

theorem covered_step {B : BaseKind} {rs : List (List ℕ)} {xs : List ℕ} (ys cert : List ℕ)
    (hl : xs.length < B.numChords) (hc : checkRow B xs ys cert = true)
    (children : ∀ y ∈ ys, Covered B rs (xs ++ [y])) : Covered B rs xs := by
  intro c hx
  obtain ⟨a, ha, he⟩ := elem_surjective (c ⟨xs.length, hl⟩)
  let z := cert[a]?.getD 60
  have hz : checkEntry B xs ys a z = true := every_iff.mp hc a ha
  unfold checkEntry at hz
  split at hz
  · rename_i hg
    obtain ⟨hf, hy⟩ := Bool.and_eq_true_iff.mp hz
    have h : Agrees (twist (elem z) c) (xs ++ [conjCode z a]) := by
      apply agrees_snoc (agrees_twist hx hg hf) hl
      rw [twist, ← he, elem_conj hg ha]
    have e : twist (elem z)⁻¹ (twist (elem z) c) = c := by rw [twist_mul, inv_mul_cancel, twist_one]
    rcases children _ (List.contains_iff_mem.mp hy) _ h with hshort | ⟨r, hr, g, hcg⟩
    · exact Or.inl (e ▸ twist_short (elem z)⁻¹ hshort)
    · refine Or.inr ⟨r, hr, (elem z)⁻¹ * g, ?_⟩
      rw [← twist_mul, ← hcg, e]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
    have h := checkWalk_sound (agrees_snoc hx hl he.symm) (n := z % 64) (w := z / 64)
      (by omega) hz.2
    left
    rcases hz.1 with (e | e) | e
    · rw [e] at h; exact .inl h
    · rw [e] at h; exact .inr (.inl h)
    · rw [e] at h; exact .inr (.inr h)

end A5Lifts
