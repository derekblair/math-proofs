import MathProofs.Erdos151.RamseySpokeBound

/-! Compute each signature by intersecting the columns for its set bits.
The supplied factorization is checked against all maximal row masks in order.
Arbitrary column masks, duplicate factors and empty products are allowed. -/
namespace Erdos151.ActiveCuts.RowMasks.Columns104

theorem union (k a b : ℕ) (ts : List (ℕ × ℕ)) :
    signatureAt k (a ||| b) ts = signatureAt k a ts &&& signatureAt k b ts := by
  induction ts with
  | nil => simp [signatureAt]
  | cons t ts ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    have one (j : ℕ) : (1 : ℕ).testBit j = decide (0 = j) := Nat.testBit_two_pow (n := 0) (m := j)
    cases i with
    | zero =>
      simp only [signatureAt,Nat.and_or_distrib_left,Nat.or_eq_zero_iff,Nat.testBit_and,
        Nat.testBit_or,Nat.testBit_shiftLeft]
      split_ifs <;> simp_all
    | succ i =>
      simp only [signatureAt,ih,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft]
      split_ifs <;> simp [one]

def product (base : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,base)
  | p :: ps =>
    let z := product base ps
    (p.1 ||| z.1, p.2 &&& z.2)

theorem eval (k : ℕ) (ts : List (ℕ × ℕ)) (ps : List (ℕ × ℕ))
    (h : ∀ p ∈ ps, p.2 = signatureAt k p.1 ts) :
    let z := product (signatureAt k 0 ts) ps
    z.2 = signatureAt k z.1 ts := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih fun q i => h q (List.mem_cons_of_mem _ i)
    simp only [product,union,h p (List.mem_cons_self ..),tail]

def expand (base : ℕ) (cs : List (ℕ × ℕ)) (ids : List (List ℕ)) :=
  ids.map fun js => product base (js.map fun i => cs.getD i (0,base))

theorem correct {k base : ℕ} {ts cs : List (ℕ × ℕ)} {ids : List (List ℕ)} {xs : List ℕ}
    (unit : signatureAt k 0 ts = base)
    (cols : cs.all (fun p => p.2 == signatureAt k p.1 ts) = true)
    (data : (expand base cs ids).map Prod.fst = ts.map Prod.fst)
    (values : (expand base cs ids).map Prod.snd = xs) :
    ts.map (fun z => signatureAt k z.1 ts) = xs := by
  have ok (i : ℕ) :
      let p := cs.getD i (0,base)
      p.2 = signatureAt k p.1 ts := by
    by_cases j : i < cs.length
    · rw [← List.getElem_eq_getD (h := j)]
      exact eq_of_beq (List.all_eq_true.mp cols _ (List.getElem_mem j))
    simp [List.getD,List.getElem?_eq_none (Nat.le_of_not_lt j),unit]
  have eq (p) (j : p ∈ expand base cs ids) : p.2 = signatureAt k p.1 ts := by
    obtain ⟨js,_,rfl⟩ := List.mem_map.mp j
    subst base
    apply eval
    intro q i
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp i
    exact ok a
  have both := congrArg (List.map (fun a => signatureAt k a ts)) data
  simp only [List.map_map,Function.comp_def] at both
  rw [← values,← both]
  exact List.map_congr_left fun p j => (eq p j).symm

end Erdos151.ActiveCuts.RowMasks.Columns104
