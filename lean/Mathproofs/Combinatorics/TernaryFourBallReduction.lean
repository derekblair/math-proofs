import Mathproofs.Combinatorics.HammingBurningExact25
import Mathproofs.Combinatorics.TernaryPackedBox

/-!
# Four-ball lower bounds for ternary Hamming burning

A burning sequence of length `L` in `H(n,3)` has centres `v₁, …, v_L`, with ball radii
`L-1, …, 0`. The words outside the first four balls must all lie in the last `L - 4` balls,
which hold at most `Σ_{r < L-4} |Γ_r|` words.

This file reduces "more words lie outside the first four balls" to a finite statement
about six column types. It works for every `n` and `L`.

* Relabelling symbols column by column normalizes the four centres
  (`normalize_quad_columns`).
* Splitting a block of equal symbols never increases the outside count. This is the
  supermodularity of box counts (`suffix_mass_rect`); see `fineOf_le`. So every column can
  be replaced by one of the six *finest* columns, whose four symbols form one pair and two
  singletons (`Fine`).
* The outside count then depends only on the six multiplicities (`perm_blocks`).

`no_cover_of_fine_bound` is the resulting criterion.
-/

namespace FourBall
open TernaryCover HammingCover PackedBox

/-! ## The six finest columns -/

/-- Columns whose four symbols form one pair and two singletons. `p12` pairs the first two
centres, and so on. -/
inductive Fine where
  | p12 | p13 | p23 | p14 | p24 | p34
  deriving DecidableEq, Repr

/-- The normalized column of each finest type. -/
def Fine.col : Fine → Triple × Digit
  | .p12 => (representative .aab, .c)
  | .p13 => (representative .aba, .c)
  | .p23 => (representative .abb, .c)
  | .p14 => (representative .abc, .a)
  | .p24 => (representative .abc, .b)
  | .p34 => (representative .abc, .c)

/-- Counter bumps of a finest column. -/
def fineStep (f : Fine) (d : Digit) : Vec 4 := bumpFour f.col d

/-- The finest column chosen below each normalized column kind. -/
def fineOf : TripleKind × Digit → Fine
  | (.abc, .a) => .p14
  | (.abc, .b) => .p24
  | (.abc, .c) => .p34
  | (.aba, _) => .p13
  | (.abb, _) => .p23
  | (.aab, _) => .p12
  | (.aaa, _) => .p12

/-- Splitting the triple block of an `aaa` column: `x₁x₂ + x₃ + x₄` counts no more than
`x₁x₂x₃x₄ + 2` or `x₁x₂x₃ + x₄ + 1`. -/
theorem aaa_le (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (d : Digit) (s : Vec 4) :
    mass bumpFour accept ((representative .aab, .c) :: cs) s ≤
      mass bumpFour accept ((representative .aaa, d) :: cs) s := by
  let f := mass bumpFour accept cs
  have r1100_0010 := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 1 0 0) (v4 0 0 1 0)
    (v4_disj 1 1 0 0 0 0 1 0 (by decide) (by decide) (by decide) (by decide)) s
  simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at r1100_0010
  cases d
  · have h1 := refineFourth_aab accept cap hcap cs .b s
    have h2 : mass bumpFour accept ((representative .aab, .b) :: cs) s ≤
        mass bumpFour accept ((representative .aaa, .a) :: cs) s := by
      change f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 1)) + f (plus s (v4 0 0 0 0)) ≤
        f (plus s (v4 1 1 1 1)) + f (plus s (v4 0 0 0 0)) + f (plus s (v4 0 0 0 0))
      have h := suffix_mass_rect bumpFour accept cap hcap cs (v4 1 1 0 0) (v4 0 0 1 1)
        (v4_disj 1 1 0 0 0 0 1 1 (by decide) (by decide) (by decide) (by decide)) s
      simp only [plus_assoc, v4_add, Nat.add_zero, Nat.zero_add] at h
      simp only [v4_zero_right]
      dsimp [f]
      omega
    exact Nat.le_trans h1 h2
  · change f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 1 1 0)) + f (plus s (v4 0 0 0 1)) + f (plus s (v4 0 0 0 0))
    simp only [v4_zero_right]
    dsimp [f]
    omega
  · change f (plus s (v4 1 1 0 0)) + f (plus s (v4 0 0 1 0)) + f (plus s (v4 0 0 0 1)) ≤
      f (plus s (v4 1 1 1 0)) + f (plus s (v4 0 0 0 0)) + f (plus s (v4 0 0 0 1))
    simp only [v4_zero_right]
    dsimp [f]
    omega

/-- Replacing a normalized column by its finest column never increases the count. -/
theorem fineOf_le (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i)
    (cs : List (Triple × Digit)) (k : TripleKind × Digit) (s : Vec 4) :
    mass bumpFour accept ((fineOf k).col :: cs) s ≤
      mass bumpFour accept (quadRepresentative k :: cs) s := by
  obtain ⟨t, d⟩ := k
  cases t with
  | aaa => exact aaa_le accept cap hcap cs d s
  | aab => exact refineFourth_aab accept cap hcap cs d s
  | aba => exact refineFourth_aba accept cap hcap cs d s
  | abb => exact refineFourth_abb accept cap hcap cs d s
  | abc => cases d <;> exact Nat.le_refl _

theorem fine_refine (accept : Vec 4 → Bool) (cap : Vec 4)
    (hcap : ∀ s, accept s = true ↔ ∀ i, s i ≤ cap i) (ks : List (TripleKind × Digit)) :
    ∀ s, mass bumpFour accept ((ks.map fineOf).map Fine.col) s ≤
      mass bumpFour accept (ks.map quadRepresentative) s := by
  induction ks with
  | nil => intro s; exact Nat.le_refl _
  | cons k ks ih =>
    intro s
    simp only [List.map_cons]
    apply Nat.le_trans (fineOf_le accept cap hcap ((ks.map fineOf).map Fine.col) k s)
    exact prefix_preserves_mass_le bumpFour accept [quadRepresentative k] _ _ ih s

/-! ## Profiles -/

/-- Multiplicities of the six finest columns, in the order `p12 p13 p23 p14 p24 p34`. -/
abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat

def Profile.total (p : Profile) : Nat :=
  p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2

/-- The grouped column list of a profile. -/
def blocks (p : Profile) : List Fine :=
  List.replicate p.1 .p12 ++ List.replicate p.2.1 .p13 ++ List.replicate p.2.2.1 .p23 ++
    List.replicate p.2.2.2.1 .p14 ++ List.replicate p.2.2.2.2.1 .p24 ++
    List.replicate p.2.2.2.2.2 .p34

def profileOf (fs : List Fine) : Profile :=
  (fs.count .p12, fs.count .p13, fs.count .p23, fs.count .p14, fs.count .p24, fs.count .p34)

theorem perm_blocks (fs : List Fine) : fs.Perm (blocks (profileOf fs)) := by
  apply List.perm_iff_count.mpr
  intro x
  cases x <;> simp [blocks, profileOf, List.count_append, List.count_replicate]

theorem total_profileOf (fs : List Fine) : (profileOf fs).total = fs.length := by
  have h := (perm_blocks fs).length_eq
  simp only [blocks, List.length_append, List.length_replicate] at h
  rw [h]
  rfl

/-! ## Words outside four balls -/

/-- Agreement caps of the first four balls of a length-`L` burning sequence in `H(n,3)`:
a word is outside the ball of radius `L-1-i` exactly when it agrees with the centre in at
most `n - L + i` places. -/
def caps (n L : Nat) : Vec 4 := fun i => n - L + i.val

theorem caps_iff (n L : Nat) (s : Vec 4) :
    inBox (caps n L) s = true ↔ ∀ i, s i ≤ caps n L i := inBox_iff _ _

theorem inBox_iff_four (c v : Vec 4) :
    inBox c v = true ↔ (v 0 ≤ c 0 ∧ v 1 ≤ c 1 ∧ v 2 ≤ c 2 ∧ v 3 ≤ c 3) := by
  simp only [inBox, decide_eq_true_eq]

theorem outside_four_iff (p0 p1 p2 p3 : List Digit → Bool) (w : List Digit) :
    outside [p0, p1, p2, p3] w = true ↔
      (p0 w = false ∧ p1 w = false ∧ p2 w = false ∧ p3 w = false) := by
  show (!(p0 w || (p1 w || (p2 w || (p3 w || false))))) = true ↔ _
  cases p0 w <;> cases p1 w <;> cases p2 w <;> cases p3 w <;> decide

theorem run_balance (cols : List QuadColumn) (w : List Digit) (hw : w.length = cols.length)
    (i : Fin 4) (proj : QuadColumn → Digit)
    (hs : ∀ c d, bump4 c d i = bit (decide (d = proj c))) :
    run bump4 (fun _ => 0) cols w i + hamming (cols.map proj) w = cols.length := by
  rw [run_coordinate_matches bump4 i proj hs]
  have h := hamming_add_matches (cols.map proj) w (by simp [hw])
  simp only [List.length_map] at h
  omega

/-- The words outside four balls whose radii are below `n` are counted by `mass` over the
columns: a word lies outside the ball of radius `r` around a centre exactly when it agrees
with the centre in at most `n - 1 - r` places. -/
theorem count_outside_quad (n r0 r1 r2 r3 : Nat) (h0 : r0 < n) (h1 : r1 < n) (h2 : r2 < n)
    (h3 : r3 < n) (a b c d : List Digit)
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) (hd : d.length = n) :
    count (outside [inHammingBall a r0, inHammingBall b r1, inHammingBall c r2,
      inHammingBall d r3]) (words n) =
      mass bump4 (inBox (v4 (n-1-r0) (n-1-r1) (n-1-r2) (n-1-r3))) (zipQuad a b c d)
        (fun _ => 0) := by
  obtain ⟨p0, p1, p2, p3⟩ :=
    zipQuad_project a b c d (hb.trans ha.symm) (hc.trans ha.symm) (hd.trans ha.symm)
  have hlen : (zipQuad a b c d).length = n := by
    have := congrArg List.length p3
    simpa [hd] using this
  rw [mass_eq_word_count, hlen]
  apply count_congr_on_words
  intro w hw
  have hw' : w.length = (zipQuad a b c d).length := by rw [hlen]; exact member_word_length hw
  have e0 := run_balance (zipQuad a b c d) w hw' 0 (fun q => q.1.1) (by intro c d; rfl)
  have e1 := run_balance (zipQuad a b c d) w hw' 1 (fun q => q.1.2.1) (by intro c d; rfl)
  have e2 := run_balance (zipQuad a b c d) w hw' 2 (fun q => q.1.2.2) (by intro c d; rfl)
  have e3 := run_balance (zipQuad a b c d) w hw' 3 Prod.snd (by intro c d; rfl)
  rw [List.map_map] at p0 p1 p2
  rw [show (fun q : QuadColumn => q.1.1) = Prod.fst ∘ Prod.fst from rfl, p0, hlen] at e0
  rw [show (fun q : QuadColumn => q.1.2.1) = (fun t : Triple => t.2.1) ∘ Prod.fst from rfl,
    p1, hlen] at e1
  rw [show (fun q : QuadColumn => q.1.2.2) = (fun t : Triple => t.2.2) ∘ Prod.fst from rfl,
    p2, hlen] at e2
  rw [p3, hlen] at e3
  have c0 : v4 (n-1-r0) (n-1-r1) (n-1-r2) (n-1-r3) 0 = n-1-r0 := rfl
  have c1 : v4 (n-1-r0) (n-1-r1) (n-1-r2) (n-1-r3) 1 = n-1-r1 := rfl
  have c2 : v4 (n-1-r0) (n-1-r1) (n-1-r2) (n-1-r3) 2 = n-1-r2 := rfl
  have c3 : v4 (n-1-r0) (n-1-r1) (n-1-r2) (n-1-r3) 3 = n-1-r3 := rfl
  rw [Bool.eq_iff_iff, outside_four_iff, inBox_iff_four, c0, c1, c2, c3]
  simp only [inHammingBall, decide_eq_false_iff_not, Nat.not_le]
  omega

theorem caps_eq_v4 (n L : Nat) (hL : 4 ≤ L) (hLn : L ≤ n) :
    caps n L = v4 (n-1-(L-1)) (n-1-(L-2)) (n-1-(L-3)) (n-1-(L-4)) := by
  funext i
  match i with
  | ⟨0, _⟩ => show n - L + 0 = n-1-(L-1); omega
  | ⟨1, _⟩ => show n - L + 1 = n-1-(L-2); omega
  | ⟨2, _⟩ => show n - L + 2 = n-1-(L-3); omega
  | ⟨3, _⟩ => show n - L + 3 = n-1-(L-4); omega

/-- The words outside the first four balls are counted by `mass` over the columns. -/
theorem count_outside_four (n L : Nat) (hL : 4 ≤ L) (hLn : L ≤ n) (a b c d : List Digit)
    (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) (hd : d.length = n) :
    count (outside [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3),
      inHammingBall d (L-4)]) (words n) =
      mass bump4 (inBox (caps n L)) (zipQuad a b c d) (fun _ => 0) := by
  rw [caps_eq_v4 n L hL hLn]
  exact count_outside_quad n (L-1) (L-2) (L-3) (L-4) (by omega) (by omega) (by omega)
    (by omega) a b c d ha hb hc hd

/-! ## The criterion -/

theorem mass_bump4_eq (accept : Vec 4 → Bool) (cs : List QuadColumn) (s : Vec 4) :
    mass bump4 accept cs s = mass bumpFour accept cs s := rfl

/-- The outside count of any four centres is at least the outside count of a profile of
finest columns with the same number of columns. -/
theorem exists_fine_profile_le (n L : Nat) (cols : List QuadColumn) :
    ∃ p : Profile, p.total = cols.length ∧
      mass fineStep (inBox (caps n L)) (blocks p) (fun _ => 0) ≤
        mass bump4 (inBox (caps n L)) cols (fun _ => 0) := by
  let ks := cols.map quadKind
  let fs := ks.map fineOf
  refine ⟨profileOf fs, by rw [total_profileOf]; simp [fs, ks], ?_⟩
  have hfine : mass fineStep (inBox (caps n L)) fs (fun _ => 0) =
      mass bumpFour (inBox (caps n L)) (fs.map Fine.col) (fun _ => 0) :=
    (mass_map_local bumpFour Fine.col _ fs _).symm
  rw [← mass_perm fineStep _ (perm_blocks fs), normalize_quad_columns,
    ← mass_map_local bump4 quadRepresentative, mass_bump4_eq, hfine]
  exact fine_refine _ _ (caps_iff n L) ks _

/-- **Four-ball criterion.** Suppose every profile of `n` finest columns leaves more words
outside the first four balls than the last `L - 4` balls can hold. Then `H(n,3)` has no
burning sequence of length `L`. -/
theorem no_cover_of_fine_bound (n L : Nat) (hL : 4 ≤ L) (hLn : L ≤ n)
    (hcert : ∀ p : Profile, p.total = n →
      (ballSlice n 0 (L-4)).sum < mass fineStep (inBox (caps n L)) (blocks p) (fun _ => 0)) :
    ¬ HasHammingBurningCover n L := by
  rintro ⟨center, hcenter, hcover⟩
  let roster : List (List Digit) := List.ofFn center
  have hl : roster.length = L := by simp [roster]
  have hc : ∀ x ∈ roster, x.length = n := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact hcenter i
  have hp : ∀ w ∈ words n, over (descendingHammingBalls roster) w = true := by
    intro w hw
    obtain ⟨i, hi⟩ := hcover w hw
    let j : Fin roster.length := ⟨i.val, by simpa only [hl] using i.isLt⟩
    apply descendingWitness roster w j
    have hjEq : roster.get j = center i := by
      change (List.ofFn center)[j.val]'(by exact j.isLt) = center i
      rw [List.getElem_ofFn] <;> rfl
    rw [hjEq]
    simpa only [hl] using hi
  obtain ⟨a, b, c, d, tail, he⟩ : ∃ a b c d tail, roster = a :: b :: c :: d :: tail := by
    match roster, hl with
    | a :: b :: c :: d :: tail, _ => exact ⟨a, b, c, d, tail, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
    | [_, _], h => simp at h; omega
    | [_, _, _], h => simp at h; omega
  rw [he] at hl hc hp
  have ht : tail.length = L - 4 := by simp only [List.length_cons] at hl; omega
  have ha : a.length = n := hc a (by simp)
  have hb : b.length = n := hc b (by simp)
  have hcc : c.length = n := hc c (by simp)
  have hd : d.length = n := hc d (by simp)
  have htcap : capacities (words n) (descendingHammingBalls tail) =
      (ballSlice n 0 (L-4)).sum := by
    rw [descending_capacity n tail (fun e he => hc e (by simp [he])), ht]
  let pre := [inHammingBall a (L-1), inHammingBall b (L-2), inHammingBall c (L-3),
    inHammingBall d (L-4)]
  have hsplit : descendingHammingBalls (a :: b :: c :: d :: tail) =
      pre ++ descendingHammingBalls tail := by
    show inHammingBall a (tail.length + 1 + 1 + 1) :: inHammingBall b (tail.length + 1 + 1) ::
      inHammingBall c (tail.length + 1) :: inHammingBall d tail.length ::
        descendingHammingBalls tail = _
    rw [show tail.length + 1 + 1 + 1 = L - 1 by omega, show tail.length + 1 + 1 = L - 2 by omega,
      show tail.length + 1 = L - 3 by omega, ht]
    rfl
  obtain ⟨p, hpt, hple⟩ := exists_fine_profile_le n L (zipQuad a b c d)
  have hzl : (zipQuad a b c d).length = n := by
    have := congrArg List.length (zipQuad_project a b c d (hb.trans ha.symm)
      (hcc.trans ha.symm) (hd.trans ha.symm)).2.2.2
    simpa [hd] using this
  have hout := count_outside_four n L hL hLn a b c d ha hb hcc hd
  have hlt : capacities (words n) (descendingHammingBalls tail) <
      count (outside pre) (words n) := by
    rw [htcap, hout]
    exact Nat.lt_of_lt_of_le (hcert p (hpt.trans hzl)) hple
  apply prefix_obstruction (words n) pre (descendingHammingBalls tail) hlt
  intro w hw
  have hword := hp w hw
  rw [hsplit] at hword
  simpa [over, List.any_append] using hword

end FourBall

#print axioms FourBall.exists_fine_profile_le
#print axioms FourBall.no_cover_of_fine_bound
