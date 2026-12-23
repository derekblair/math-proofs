import MathProofs.Erdos151.RamseySevenContact
import MathProofs.Erdos151.RamseyCountMatch

/-! Farkas leaves with supporting lines for the blank neighbors of a class.
A binary split branches on the number of edges between two classes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

namespace Contact

variable {cfg : Config} {m : ℕ} {L : Fin 34 → Finset (Fin 6)}
    {X : Fin 34 → Finset (Fin 34)}

/-- The coefficient q multiplies the mass, p is the slope numerator.
For q = 0 the line tests a bound on the blank degree alone. -/
inductive Entry (n : ℕ) where
  | basic (row : Row n)
  | line (blankPos pos : Fin n) (insidePos : List (Fin n)) (q : ℕ) (p b : ℤ)

/-- Evaluate the four possible blank degrees against the certified floor. -/
def point (cfg : Config) (i : Fin cfg.n) (q : ℕ) (p b : ℤ) (d : ℕ) : Bool :=
  let K := cfg.lab i
  let n := ((cfg.insideList K).map cfg.size).sum - 1 - d
  decide (n < cutoff (2 + K.card) →
    b + p * d ≤ (q : ℤ) * (((least (2 + K.card) n).getD 0 +
      2 * d + ∑ a ∈ K, (d + cfg.count {a} - 4) : ℕ) : ℤ))

def Entry.ok (cfg : Config) (path : List (Row cfg.n)) : Entry cfg.n → Bool
  | .basic e => e.upper && (e.plain && e.kind.ok cfg &&
      (e.kind.base || path.any fun a => a = .pos e.kind))
  | .line j i T q p b => decide (cfg.lab j = ∅ ∧ j ≠ i ∧ 2 ≤ (cfg.lab i).card ∧
      T = cfg.insideList (cfg.lab i)) && (List.range 4).all (point cfg i q p b)

def Entry.row (cfg : Config) : Entry cfg.n → FRow (Fin cfg.n × Fin cfg.n)
  | .basic e => e.row cfg
  | .line j i T q p b =>
    ⟨fun u => (cfg.size i : ℤ) * q * (Kind.innerFloor (cfg.lab i) T).coeff u -
       p * pairCoeff i j u, 2 * ((cfg.size i : ℤ) * b)⟩

/-- The actual total m can be less than the total in the certificate. -/
structure Realization (cfg : Config) (m : ℕ) (X : Fin 34 → Finset (Fin 34))
    (L : Fin 34 → Finset (Fin 6)) where
  layer : layerTest 9 6 30 118 134 X L false = true
  r : ResidualGraph 118 134 X
  upper : m ≤ cfg.total
  count : ∀ c, (cls L c).card = cfg.count c
  seven : (blank L).card = 7
  ctx : Ctx r.graph L (cfg.at m)

theorem Realization.line (a : Realization cfg m X L) (j i : Fin cfg.n)
    (T : List (Fin cfg.n)) (q : ℕ) (p b : ℤ)
    (valid : Entry.ok cfg [] (.line j i T q p b) = true) :
    let e := Entry.row cfg (.line j i T q p b)
    e.bound ≤ ∑ u ∈ cfg.unknowns, e.coeff u * val a.r.graph L cfg u := by
  obtain ⟨h, hp⟩ := Bool.and_eq_true _ _ |>.mp valid
  obtain ⟨hj, ne, hk, rfl⟩ := of_decide_eq_true h
  let K := cfg.lab i
  have sz : (cls L K).card = cfg.size i := a.ctx.sizes i
  have card : (Frozen.inside L K).card = ((cfg.insideList K).map cfg.size).sum :=
    a.ctx.inside_card K
  have line := Frozen.contact_line a.r a.layer a.seven hk p b q (by
    intro d hd
    have hh := List.all_eq_true.mp hp d (List.mem_range.mpr (by have := hd.1; omega))
    have small := hd.2
    rw [card] at small
    unfold point at hh
    have t := of_decide_eq_true hh small
    unfold contactFloor
    rw [card]
    simp only [group_cls, a.count]
    exact t)
  have eq : pairSum a.r.graph L cfg i j = 2 * (links a.r.graph (cls L K) (blank L) : ℤ) := by
    rw [pairSum, ite_eq_right (Ne.symm ne)]
    simp only [val, hj, blank_cls]
    rw [links_flip a.r.graph (cls L ∅) (cls L (cfg.lab i))]
    change _ = 2 * (links a.r.graph (cls L (cfg.lab i)) (cls L ∅) : ℤ)
    ring
  have span : ∑ x, ∑ y, (Kind.innerFloor K (cfg.insideList K)).coeff (x,y) *
      val a.r.graph L cfg (x,y) = (mass a.r.graph (Frozen.inside L K) : ℤ) := by
    simp only [Kind.coeff]
    have t := a.ctx.row_set ((cfg.at m).insideList K)
    rw [a.ctx.inside_biUnion K] at t
    exact t
  have pair : ∑ x, ∑ y, pairCoeff i j (x,y) * val a.r.graph L cfg (x,y) =
      pairSum a.r.graph L cfg i j := row_ge i j 0
  dsimp only [Entry.row]
  rw [sum_unknowns (cfg := cfg) a.ctx.toRows _ (fun i j hd => by
    have hv : val a.r.graph L cfg (i,j) = 0 :=
      Erdos151.Rows.val_apart (cfg := cfg) a.ctx.toRows hd
    rw [hv, mul_zero])]
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum]
  rw [span, pair, eq]
  rw [sz] at line
  linarith only [line]

theorem Realization.holds (a : Realization cfg m X L) {path : List (Row cfg.n)}
    (hpath : ∀ e ∈ path, Holds a.r.graph L (cfg.at m) e)
    (e : Entry cfg.n) (valid : Entry.ok cfg path e = true) :
    (e.row cfg).bound ≤ ∑ u ∈ cfg.unknowns, (e.row cfg).coeff u * val a.r.graph L cfg u := by
  cases e with
  | line j i T q p b => exact a.line j i T q p b valid
  | basic e =>
    obtain ⟨hu, hv⟩ := Bool.and_eq_true _ _ |>.mp valid
    have hh := a.ctx.entry_holds a.layer a.r rfl path e (by erw [Kind.ok_at cfg m e.kind]; exact hv) hpath
    unfold Holds at hh
    erw [Row.coeff_at cfg m e] at hh
    exact (Row.bound_at a.upper e hu).trans hh

def rows (cfg : Config) (es : List (Entry cfg.n × ℤ)) :=
  es.map fun e => (e.1.row cfg, e.2)

def Closed (cfg : Config) (path : List (Row cfg.n)) : Prop :=
  ∀ {m X L} (a : Realization cfg m X L), (∀ e ∈ path, Holds a.r.graph L (cfg.at m) e) → False

theorem leaf {path : List (Row cfg.n)} (es : List (Entry cfg.n × ℤ))
    (valid : (es.all fun e => Entry.ok cfg path e.1) = true)
    (cert : Farkas.check cfg.unknownList (rows cfg es) = true) : Closed cfg path := by
  intro m X L a hpath
  apply Farkas.sound _ (val a.r.graph L cfg) _ (fun u _ => val_nonneg _ _ _ u) _ cert
  intro e he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  rw [← List.sum_toFinset _ cfg.unknownList_nodup]
  exact a.holds hpath u.1 (List.all_eq_true.mp valid u hu)

theorem branch {path : List (Row cfg.n)} (i j : Fin cfg.n) (k : ℕ)
    (lo : Closed cfg (.pos (.le i j k) :: path))
    (hi : Closed cfg (.pos (.ge i j k) :: path)) : Closed cfg path := by
  intro m X L a hpath
  by_cases h : pairSum a.r.graph L (cfg.at m) i j ≤ 2 * (k : ℤ)
  · apply lo a
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact a.ctx.holds_le i j k h
    · exact hpath e he
  · apply hi a
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact a.ctx.holds_ge i j k h
    · exact hpath e he

theorem dead (plain : cfg.plainE) (seven : cfg.count ∅ = 7) (closed : Closed cfg [])
    {ms ss : List ℕ} (hms : cfg.labels.map Finset.mask = ms)
    (hss : cfg.sizes = ss) (hb : (ss.all fun x => Nat.blt x 256) = true) :
    Cnt.Dead cfg.total (ms.zip ss) := by
  subst hms hss
  have hs : ∀ x ∈ cfg.sizes, x < 256 := by
    intro x hx
    rw [List.all_eq_true] at hb
    exact Nat.blt_eq.mp (hb x hx)
  have hnd : (cfg.labels.map Finset.mask).Nodup := plain.1.map fun _ _ h => Finset.mask_inj h
  have hlen : (cfg.labels.map Finset.mask).length = cfg.sizes.length := by
    rw [List.length_map]; exact plain.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold Cnt.keys
    rw [List.map_fst_zip (le_of_eq hlen)]
    exact hnd
  · intro p hp
    obtain ⟨c, _, hc⟩ := List.mem_map.mp (List.of_mem_zip (a := p.1) (b := p.2) hp).1
    exact ⟨c, hc⟩
  · exact fun p hp => hs _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2
  · intro X L ok hm hc
    have r := residual_of_layer ok
    have hcount : ∀ c, (cls L c).card = cfg.count c := fun c => by
      rw [hc c]
      exact (Config.sizesOf_eq_dig _ _ hlen hnd hs _).symm
    have seen : SeesRows r.graph L := fun x i hi => by
      obtain ⟨y, hy, hx⟩ := (conditions ok).2.2.2.1 x i hi
      exact ⟨y, mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩⟩
    have fits : ClassMatch L cfg :=
      ⟨by rw [Frozen.blank_cls]; exact hcount ∅, fun a => by rw [Frozen.group_cls]; exact hcount {a},
        fun c _ => hcount c⟩
    have mass := r.mass_eq
    generalize (∑ i, (X i).card) = k at hm mass
    exact closed (m := k) (X := X) (L := L)
      ⟨ok, r, hm, hcount, by rw [blank_cls, hcount, seven],
        (fits.at k).ctx plain (of_layer r ok) (covers_blanks ok) seen mass⟩
      (fun _ h => absurd h List.not_mem_nil)

end Contact
end Erdos151
