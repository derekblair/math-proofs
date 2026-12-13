import MathProofs.Erdos902.PaleyRepair.Statement
import MathProofs.Erdos902.PaleyRepair.Kernel

/-!
# The computational model of `P₆₇` and `T = P₆₇ − 66`

* `sqMask`: the squares modulo 67 as a bitmask; `isSquare_iff_sqMask` connects it to
  `IsSquare` in `ZMod 67`.
* `paley_iff_val`: the Paley arc relation in terms of residues.
* `inP`: in-neighbourhood bitmasks of `P₆₇` (`paley_iff_inP`).
* `V = Fin 66` and `emb : V → ZMod 67`, `i ↦ i`: the vertices of `P₆₇` other than
  `66 = -1`.
* `T`: the arc relation of `P₆₇ − 66` on `V`, read off the bitmask table `inT`;
  `T_iff_paley` shows `T i j ↔ paley (emb i) (emb j)`.
* `InA`: the out-neighbourhood `A = N⁺(66)` of the deleted vertex
  (`InA_iff`: `InA x ↔ paley 66 (emb x)`).

Every table is a literal (printed by `preprints/erdos-902-paley67-repair/lean_literals.py`)
that is re-checked against its definition by the kernel. `toFS` turns index lists into vertex
sets.
-/

namespace PaleyRepair

/-! ## Squares modulo 67 -/

/-- Bit `n` of `sqMask` is set iff `n ≡ t² (mod 67)` for some `t` (so bit `0` is set). -/
def sqMask : ℕ := 61808106872519771731

theorem sqMask_sq : ∀ t < 67, sqMask.testBit (t * t % 67) = true := by decide +kernel

theorem sqMask_root : ∀ n < 67, sqMask.testBit n = true → ∃ t < 67, t * t % 67 = n := by
  decide +kernel

theorem isSquare_iff_sqMask (d : ZMod 67) : IsSquare d ↔ sqMask.testBit d.val = true := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [ZMod.val_mul]
    exact sqMask_sq _ (ZMod.val_lt r)
  · intro h
    obtain ⟨t, ht, htd⟩ := sqMask_root _ (ZMod.val_lt d) h
    refine ⟨(t : ZMod 67), ZMod.val_injective 67 ?_⟩
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt ht, htd]

theorem natCast_sub_val (a b : ℕ) (ha : a < 67) :
    ((b : ZMod 67) - (a : ZMod 67)).val = (b + (67 - a)) % 67 := by
  have : ((b : ZMod 67) - (a : ZMod 67)) = ((b + (67 - a) : ℕ) : ZMod 67) := by
    rw [Nat.cast_add, Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
  rw [this, ZMod.val_natCast]

theorem natCast_inj_lt {a b : ℕ} (ha : a < 67) (hb : b < 67) :
    (a : ZMod 67) = (b : ZMod 67) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The Paley arcs between residues `a, b < 67`. -/
theorem paley_natCast_iff {a b : ℕ} (ha : a < 67) (hb : b < 67) :
    paley (a : ZMod 67) (b : ZMod 67) ↔
      (a ≠ b ∧ sqMask.testBit ((b + (67 - a)) % 67) = true) := by
  unfold paley
  rw [isSquare_iff_sqMask, natCast_sub_val a b ha, Ne, Ne, natCast_inj_lt ha hb]

theorem paley_iff_val (x y : ZMod 67) :
    paley x y ↔ (x.val ≠ y.val ∧ sqMask.testBit ((y.val + (67 - x.val)) % 67) = true) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  exact paley_natCast_iff (ZMod.val_lt x) (ZMod.val_lt y)

/-- For distinct residues exactly one of `b - a`, `a - b` is a square (`67 ≡ 3 mod 4`). -/
theorem sq_xor : allL (fun a => allL (fun b => (a == b) ||
    (sqMask.testBit ((b + (67 - a)) % 67) != sqMask.testBit ((a + (67 - b)) % 67)))
      (List.range 67)) (List.range 67) = true := by
  decide +kernel

theorem sq_xor' {a b : ℕ} (ha : a < 67) (hb : b < 67) (hab : a ≠ b) :
    (sqMask.testBit ((b + (67 - a)) % 67) = true ↔ sqMask.testBit ((a + (67 - b)) % 67) = false) := by
  have h := allL_range (allL_range sq_xor a ha) b hb
  simp only [Bool.or_eq_true, beq_iff_eq, hab, false_or, bne_iff_ne, ne_eq] at h
  cases h1 : sqMask.testBit ((b + (67 - a)) % 67) <;>
    cases h2 : sqMask.testBit ((a + (67 - b)) % 67) <;> simp_all

/-- The Paley relation of order 67 is a tournament. -/
theorem paley_isTournament : IsTournament paley where
  irrefl x h := h.1 rfl
  asymm x y h h' := by
    rw [paley_iff_val] at h h'
    have hne : x.val ≠ y.val := h.1
    have := (sq_xor' (ZMod.val_lt x) (ZMod.val_lt y) hne).1 h.2
    rw [this] at h'
    exact Bool.false_ne_true h'.2
  total x y hxy := by
    rw [paley_iff_val, paley_iff_val]
    have hne : x.val ≠ y.val := fun h => hxy (ZMod.val_injective 67 h)
    by_cases h : sqMask.testBit ((y.val + (67 - x.val)) % 67) = true
    · exact Or.inl ⟨hne, h⟩
    · right
      refine ⟨Ne.symm hne, ?_⟩
      cases h3 : sqMask.testBit ((x.val + (67 - y.val)) % 67)
      · exact absurd ((sq_xor' (ZMod.val_lt x) (ZMod.val_lt y) hne).2 h3) h
      · rfl

/-! ## In-neighbourhood masks of `P₆₇` -/

/-- Bit `i` of entry `j` is set iff `i → j` in `P₆₇`. -/
def inMaskP : List ℕ := [85765845717156641196, 23957738844636869465, 47915477689273738930, 95830955378547477860, 44087958167418542793, 88175916334837085586, 28777880079997758245, 57555760159995516490, 115111520319991032980, 82649088050305653033, 17724223510934893139, 35448447021869786278, 70896894043739572556, 141793788087479145112, 136013623585281877297, 124453294580887341667, 101332636572098270407, 55091320554520127887, 110182641109040255774, 72791329628404098621, 145582659256808197242, 143591365923939981557, 139608779258203550187, 131643605926730687447, 115713259263784961967, 83852565937893511007, 20131179286110609087, 40262358572221218174, 80524717144442436348, 13475481699208459769, 26950963398416919538, 53901926796833839076, 107803853593667678152, 68033754597658943377, 136067509195317886754, 124561065800959360581, 101548179012242308235, 55522405434808203543, 111044810869616407086, 74515669149556401245, 1457385709436389563, 2914771418872779126, 5829542837745558252, 11659085675491116504, 23318171350982233008, 46636342701964466016, 93272685403928932032, 38971418218181451137, 77942836436362902274, 8311720283049391621, 16623440566098783242, 33246881132197566484, 66493762264395132968, 132987524528790265936, 118401096467904118945, 89228240346131824963, 30882528102587236999, 61765056205174473998, 123530112410348947996, 99486272231021483065, 51398591872366553203, 102797183744733106406, 58020414899789799885, 116040829799579599770, 84507707009482786613, 21441461429289160299, 42882922858578320598]

/-- In-neighbourhood mask of the vertex `j` of `P₆₇`. -/
def inP (j : ℕ) : ℕ := inMaskP.getD j 0

theorem inMaskP_spec : allL (fun j => allL (fun i =>
    (inP j).testBit i == (!(i == j) && sqMask.testBit ((j + (67 - i)) % 67)))
      (List.range 67)) (List.range 67) = true := by
  decide +kernel

theorem paley_iff_inP (x y : ZMod 67) : paley x y ↔ (inP y.val).testBit x.val = true := by
  have h := allL_range (allL_range inMaskP_spec y.val (ZMod.val_lt y)) x.val (ZMod.val_lt x)
  rw [beq_iff_eq] at h
  rw [h, paley_iff_val]
  simp [Bool.and_eq_true, beq_eq_false_iff_ne]

/-! ## The deleted Paley tournament `T = P₆₇ − 66` on `Fin 66` -/

/-- The vertex set of `P₆₇ − 66`. -/
abbrev V := Fin 66

/-- The vertex `i : V` is the residue `i` of `ZMod 67`; the deleted vertex is `66 = -1`. -/
def emb (i : V) : ZMod 67 := (i.val : ZMod 67)

theorem emb_val (i : V) : (emb i).val = i.val := by
  unfold emb
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem emb_injective : Function.Injective emb := fun i j h =>
  Fin.ext (by rw [← emb_val i, ← emb_val j, h])

/-- Bit `i` of entry `j` is set iff `i → j` in `P₆₇ − 66`. -/
def inMaskT : List ℕ := [11978869422318434732, 23957738844636869465, 47915477689273738930, 22043979083709271396, 44087958167418542793, 14388940039998879122, 28777880079997758245, 57555760159995516490, 41324544025152826516, 8862111755467446569, 17724223510934893139, 35448447021869786278, 70896894043739572556, 68006811792640938648, 62226647290443670833, 50666318286049135203, 27545660277260063943, 55091320554520127887, 36395664814202049310, 72791329628404098621, 71795682961969990778, 69804389629101775093, 65821802963365343723, 57856629631892480983, 41926282968946755503, 10065589643055304543, 20131179286110609087, 40262358572221218174, 6737740849604229884, 13475481699208459769, 26950963398416919538, 53901926796833839076, 34016877298829471688, 68033754597658943377, 62280532900479680290, 50774089506121154117, 27761202717404101771, 55522405434808203543, 37257834574778200622, 728692854718194781, 1457385709436389563, 2914771418872779126, 5829542837745558252, 11659085675491116504, 23318171350982233008, 46636342701964466016, 19485709109090725568, 38971418218181451137, 4155860141524695810, 8311720283049391621, 16623440566098783242, 33246881132197566484, 66493762264395132968, 59200548233952059472, 44614120173065912481, 15441264051293618499, 30882528102587236999, 61765056205174473998, 49743136115510741532, 25699295936183276601, 51398591872366553203, 29010207449894899942, 58020414899789799885, 42253853504741393306, 10720730714644580149, 21441461429289160299]

/-- In-neighbourhood mask of the vertex `j` of `P₆₇ − 66`. -/
def inT (j : ℕ) : ℕ := inMaskT.getD j 0

/-- Arc relation of `P₆₇ − 66` as a boolean, read off the mask table. -/
def Tb (i j : V) : Bool := (inT j.val).testBit i.val

/-- Arc relation of `P₆₇ − 66` (see `T_iff_paley`). -/
def T (i j : V) : Prop := Tb i j = true

instance : DecidableRel T := fun i j => inferInstanceAs (Decidable (Tb i j = true))

theorem inMaskT_spec : allL (fun j => allL (fun i =>
    (inT j).testBit i == (!(i == j) && sqMask.testBit ((j + (67 - i)) % 67)))
      (List.range 66)) (List.range 66) = true := by
  decide +kernel

theorem T_iff_paley (i j : V) : T i j ↔ paley (emb i) (emb j) := by
  have h := allL_range (allL_range inMaskT_spec j.val j.isLt) i.val i.isLt
  rw [beq_iff_eq] at h
  unfold T Tb
  rw [h, paley_iff_val, emb_val, emb_val]
  simp [Bool.and_eq_true, beq_eq_false_iff_ne]

theorem T_isTournament : IsTournament T where
  irrefl x h := paley_isTournament.irrefl _ ((T_iff_paley x x).1 h)
  asymm x y h h' := paley_isTournament.asymm _ _ ((T_iff_paley x y).1 h) ((T_iff_paley y x).1 h')
  total x y hxy := by
    rw [T_iff_paley, T_iff_paley]
    exact paley_isTournament.total _ _ (fun h => hxy (emb_injective h))

theorem T_irrefl (x : V) : ¬ T x x := T_isTournament.irrefl x

theorem T_asymm {x y : V} (h : T x y) : ¬ T y x := T_isTournament.asymm x y h

theorem T_total {x y : V} (h : x ≠ y) : T x y ∨ T y x := T_isTournament.total x y h

/-! ## The out-neighbourhood `A` of the deleted vertex -/

/-- Bit `x` is set iff `66 → x` in `P₆₇`. -/
def maskA : ℕ := 30904053436259885865

/-- `x ∈ A = N⁺(66)`. -/
def InA (x : V) : Prop := maskA.testBit x.val = true

instance : DecidablePred InA := fun x => inferInstanceAs (Decidable (maskA.testBit x.val = true))

theorem maskA_spec : allL (fun x => maskA.testBit x == sqMask.testBit ((x + 1) % 67))
    (List.range 66) = true := by
  decide +kernel

theorem InA_iff (x : V) : InA x ↔ paley (66 : ZMod 67) (emb x) := by
  have h := allL_range maskA_spec x.val x.isLt
  rw [beq_iff_eq] at h
  unfold InA
  rw [h, paley_iff_val, emb_val]
  have h66 : (66 : ZMod 67).val = 66 := rfl
  rw [h66]
  have hx := x.isLt
  constructor
  · intro hb
    exact ⟨by omega, by rwa [show x.val + (67 - 66) = x.val + 1 by omega]⟩
  · rintro ⟨_, hb⟩
    rwa [show x.val + (67 - 66) = x.val + 1 by omega] at hb

/-! ## Vertex sets from index lists -/

/-- The vertices of `V` whose index occurs in the list `l`. -/
def toFS (l : List ℕ) : Finset V := Finset.univ.filter fun x => x.val ∈ l

@[simp] theorem mem_toFS {l : List ℕ} {x : V} : x ∈ toFS l ↔ x.val ∈ l := by
  simp [toFS]

theorem card_toFS {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < 66) :
    (toFS l).card = l.length := by
  have h : (toFS l).map Fin.valEmbedding = l.toFinset := by
    ext i
    simp only [Finset.mem_map, mem_toFS, Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hi
      exact ⟨⟨i, hlt i hi⟩, hi, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, List.toFinset_card_of_nodup hnd]

end PaleyRepair
