import MathProofs.HasseJump.Treedepth
import MathProofs.HasseTreedepth.Problems
import MathProofs.HasseTreedepth.Programs
import MathProofs.HasseTreedepth.Matrices

/-!
# The lift of a coded poset, in polynomial time

* Minimum-jump counts commute with relabeling (`minJumpCount_map`).
* `liftCode P` is the two-level lift of a coded poset as a code: the copies of `v` are `2v` and
  `2v + 1`. Its minimum-jump extensions are as many as the extensions of `P` (`count_liftCode`),
  it has height at most two, and the treedepth of its Hasse diagram is at most twice that of `P`
  (`height_liftCode`, `td_liftCode`).
* Every graph on a finite type has treedepth at most its number of vertices (`treedepthLE_card`).
* `liftCode` is computed in polynomial time in every cost model (`pts_liftCode`).
-/

namespace HasseJump

open Finset
open HasseTreedepth Param

/-! ### Relabeling -/

section Map

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- A list in the image of `f` is the image of a list. -/
theorem exists_map_eq (f : X → Y) :
    ∀ w : List Y, (∀ y ∈ w, ∃ x, f x = y) → ∃ u : List X, u.map f = w
  | [], _ => ⟨[], rfl⟩
  | y :: w, h => by
      obtain ⟨x, rfl⟩ := h y List.mem_cons_self
      obtain ⟨u, rfl⟩ := exists_map_eq f w (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨x :: u, rfl⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- Bumps commute with relabeling. -/
theorem bumps_map {ltX : X → X → Prop} [DecidableRel ltX] {ltY : Y → Y → Prop} [DecidableRel ltY]
    (f : X → Y) {w : List X} (h : ∀ a ∈ w, ∀ b ∈ w, ltX a b ↔ ltY (f a) (f b)) :
    bumps ltY (List.map f w) = bumps ltX w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.map_cons] at ih
      have hab : (if ltY (f a) (f b) then 1 else 0) = (if ltX a b then 1 else 0) :=
        if_congr (h a (by simp) b (by simp)).symm rfl rfl
      simp only [List.map_cons]
      rw [bumps_cons_cons, bumps_cons_cons,
        ← ih (fun a' ha' b' hb' => h a' (List.mem_cons_of_mem _ ha') b' (List.mem_cons_of_mem _ hb')),
        hab]

/-- The extensions of a set, mapped along an order embedding, are the extensions of the image. -/
theorem exts_map {ltX : X → X → Prop} {ltY : Y → Y → Prop} (f : X ↪ Y) (S : Finset X)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ltX a b ↔ ltY (f a) (f b)) :
    exts ltY (S.map f) = (exts ltX S).image (List.map f) := by
  ext w
  rw [Finset.mem_image, mem_exts]
  constructor
  · rintro ⟨hnd, hmem, hpw⟩
    obtain ⟨u, rfl⟩ := exists_map_eq f w (fun y hy => by
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 ((hmem y).1 hy)
      exact ⟨x, hx⟩)
    have humem : ∀ x, x ∈ u ↔ x ∈ S := fun x => by
      rw [← Finset.mem_map' f, ← hmem, List.mem_map]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x', hx', hxx⟩
        exact f.injective hxx ▸ hx'
    refine ⟨u, mem_exts.2 ⟨List.Nodup.of_map f hnd, humem, ?_⟩, rfl⟩
    rw [List.pairwise_map] at hpw
    exact hpw.imp_of_mem fun ha hb h hba => h ((hf _ ((humem _).1 hb) _ ((humem _).1 ha)).1 hba)
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hu
    refine ⟨hnd.map f.injective, fun y => ?_, ?_⟩
    · rw [List.mem_map, Finset.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (hmem x).1 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (hmem x).2 hx, rfl⟩
    · rw [List.pairwise_map]
      exact hpw.imp_of_mem fun ha hb h hba => h ((hf _ ((hmem _).1 hb) _ ((hmem _).1 ha)).2 hba)

/-- **Minimum-jump counts commute with relabeling.** -/
theorem minJumpCount_map {ltX : X → X → Prop} [DecidableRel ltX] {ltY : Y → Y → Prop}
    [DecidableRel ltY] (f : X ↪ Y) (S : Finset X)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ltX a b ↔ ltY (f a) (f b)) :
    minJumpCount (R := ltY) (S.map f) = minJumpCount (R := ltX) S := by
  classical
  have hb : ∀ w ∈ exts ltX S, bumps ltY (List.map f w) = bumps ltX w := by
    intro w hw
    obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hw
    refine bumps_map f ?_
    intro a ha b hab
    exact hf a ((hmem a).1 ha) b ((hmem b).1 hab)
  have hmax : maxBumps (R := ltY) (S.map f) = maxBumps (R := ltX) S := by
    unfold maxBumps
    rw [exts_map f S hf, Finset.sup_image]
    exact Finset.sup_congr rfl fun w hw => hb w hw
  unfold minJumpCount minJumpExts
  have hfi : ((exts ltX S).image (List.map f)).filter
        (fun w => bumps ltY w = maxBumps (R := ltX) S) =
      ((exts ltX S).filter (fun w => bumps ltX w = maxBumps (R := ltX) S)).image (List.map f) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hbump⟩
      obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hw
      exact ⟨w, ⟨hw, by rw [← hbump, hb w hw]⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hbump⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, by rw [← hbump, hb w hw]⟩
  rw [hmax, exts_map f S hf, hfi,
    Finset.card_image_of_injective _ (List.map_injective_iff.2 f.injective)]

end Map

/-! ### Every graph has treedepth at most its number of vertices -/

section Chain

/-- The predecessor of an index. -/
def chainParent {N : ℕ} (i : Fin N) : Option (Fin N) :=
  if 0 < (i : ℕ) then some ⟨(i : ℕ) - 1, by omega⟩ else none

theorem chainParent_pos {N : ℕ} {i : Fin N} (h : 0 < (i : ℕ)) :
    chainParent i = some ⟨(i : ℕ) - 1, by omega⟩ := by
  simp [chainParent, h]

/-- Following predecessors from `i` reaches every smaller index. -/
theorem chain_anc : ∀ k : ℕ, ∀ N : ℕ, ∀ i j : Fin N, (i : ℕ) = j + k →
    Anc (chainParent (N := N)) i j := by
  intro k
  induction k with
  | zero =>
    intro N i j h
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro N i j h
    have hj : ((⟨(i : ℕ) - 1, by omega⟩ : Fin N) : ℕ) = (j : ℕ) + k := by
      show (i : ℕ) - 1 = (j : ℕ) + k
      omega
    exact Relation.ReflTransGen.head (chainParent_pos (by omega)) (ih N _ j hj)

/-- On `Fin N`, linking every index to its predecessor is an elimination forest of every graph. -/
def chainForest (adj : Fin N → Fin N → Prop) : ElimForest (Fin N) adj N where
  parent := chainParent
  depth i := (i : ℕ) + 1
  depth_root i h := by
    have h0 : ¬ 0 < (i : ℕ) := by
      intro h0
      rw [chainParent_pos h0] at h
      exact absurd h (by simp)
    show (i : ℕ) + 1 = 1
    omega
  depth_parent i j h := by
    have h0 : 0 < (i : ℕ) := by
      by_contra h0
      have hnone : chainParent i = none := by simp [chainParent, h0]
      rw [hnone] at h
      exact absurd h (by simp)
    rw [chainParent_pos h0] at h
    have hj' : j = ⟨(i : ℕ) - 1, by omega⟩ := Option.some.inj h.symm
    subst hj'
    show (i : ℕ) + 1 = (i : ℕ) - 1 + 1 + 1
    omega
  depth_le i := by simp
  comparable i j _ := by
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with h | h | h
    · exact Or.inl (chain_anc ((i : ℕ) - j) N i j (by omega))
    · exact Or.inl (chain_anc 0 N i j (by omega))
    · exact Or.inr (chain_anc ((j : ℕ) - i) N j i (by omega))

/-- **Every graph on a finite type has treedepth at most its number of vertices.** -/
theorem treedepthLE_card {X : Type*} [Fintype X] (adj : X → X → Prop) :
    TreedepthLE adj (Fintype.card X) := by
  let e := Fintype.equivFin X
  have hcard : Fintype.card (Fin (Fintype.card X)) = Fintype.card X := Fintype.card_fin _
  have F : ElimForest (Fin (Fintype.card X)) (fun a b => adj (e.symm a) (e.symm b))
      (Fintype.card X) := chainForest _
  exact ⟨(F.comap e).mono (fun a b h => Or.inl (by simpa using h)) le_rfl⟩

end Chain

/-! ### The lift of a coded poset -/

section Code

variable (P : PosetCode)

instance : DecidableRel P.rel := fun i j => inferInstanceAs (Decidable (P.lt i j = true))

/-- The copies of the vertex `v` of a coded poset are `2v` and `2v + 1`. -/
def copy : Fin P.N × Bool → Fin (2 * P.N) := fun v =>
  ⟨2 * (v.1 : ℕ) + v.2.toNat, by
    have h1 := v.1.isLt
    have h2 : v.2.toNat ≤ 1 := by cases v.2 <;> decide
    omega⟩

theorem copy_injective : Function.Injective (copy P) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have h' : 2 * (a : ℕ) + i.toNat = 2 * (b : ℕ) + j.toNat := congrArg Fin.val h
  rcases i with _ | _ <;> rcases j with _ | _ <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at h' <;>
    first
      | exact absurd h' (by omega)
      | exact Prod.ext (Fin.ext (show (a : ℕ) = (b : ℕ) by omega)) rfl

theorem copy_bijective : Function.Bijective (copy P) :=
  (Fintype.bijective_iff_injective_and_card (copy P)).2
    ⟨copy_injective P, by simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]; ring⟩

/-- The relabeling of the lifted nodes as the indices of the lifted code. -/
noncomputable def copyE : Fin P.N × Bool ≃ Fin (2 * P.N) :=
  Equiv.ofBijective (copy P) (copy_bijective P)

/-- **The lift of a coded poset.** -/
noncomputable def liftCode : PosetCode where
  N := 2 * P.N
  lt i j := decide (LiftRel (Covers P.rel) ((copyE P).symm i) ((copyE P).symm j))

theorem liftCode_N : (liftCode P).N = 2 * P.N := rfl

noncomputable instance : DecidableRel (liftCode P).rel :=
  fun i j => inferInstanceAs (Decidable ((liftCode P).lt i j = true))

theorem rel_liftCode (i j : Fin (2 * P.N)) :
    (liftCode P).rel i j ↔ LiftRel (Covers P.rel) ((copyE P).symm i) ((copyE P).symm j) :=
  decide_eq_true_iff

theorem liftCode_relabel (x y : Fin P.N × Bool) :
    LiftRel (Covers P.rel) x y ↔ (liftCode P).rel ((copyE P) x) ((copyE P) y) := by
  rw [rel_liftCode, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The lift is a poset. -/
theorem liftCode_isPoset (hP : P.IsPoset) : (liftCode P).IsPoset := by
  have : Std.Irrefl P.rel := ⟨hP.irrefl⟩
  exact PosetCode.isPoset_of_equiv (copyE P).symm (rel_liftCode P)

set_option maxHeartbeats 2000000 in
/-- **Parsimonious lift of the code.** The minimum-jump extensions of the lift are as many as
the extensions of the poset. -/
theorem count_liftCode (hP : P.IsPoset) :
    minJumpCount (R := (liftCode P).rel) univ = P.count := by
  have : Std.Irrefl P.rel := ⟨hP.irrefl⟩
  have : IsTrans (Fin P.N) P.rel := ⟨hP.trans⟩
  have : IsStrictOrder (Fin P.N) P.rel := hP
  have hmap : minJumpCount (X := Fin (liftCode P).N) (R := (liftCode P).rel)
      ((univ.map (copyE P).toEmbedding : Finset (Fin (liftCode P).N))) =
      minJumpCount (X := Fin P.N × Bool) (R := LiftRel (Covers P.rel)) univ :=
    minJumpCount_map (ltX := LiftRel (Covers P.rel)) (ltY := (liftCode P).rel)
      (copyE P).toEmbedding univ (fun a _ b _ => liftCode_relabel P a b)
  have hu : (univ.map (copyE P).toEmbedding : Finset (Fin (liftCode P).N)) = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_map.2 ⟨(copyE P).symm i, Finset.mem_univ _, Equiv.apply_symm_apply _ _⟩
  rw [← hu, hmap, minJumpCount_lift]
  rfl

/-- **The lift has height at most two.** -/
theorem height_liftCode : (liftCode P).height ≤ 2 :=
  PosetCode.height_le_of_equiv (copyE P).symm (rel_liftCode P) (heightLE_lift _)

/-- **The treedepth of the lift is at most twice the treedepth.** -/
theorem td_liftCode_le {d : ℕ} (hP : P.IsPoset) (h : TreedepthLE (HasseAdj P.rel) d) :
    (liftCode P).td ≤ 2 * d := by
  have : Std.Irrefl P.rel := ⟨hP.irrefl⟩
  exact PosetCode.td_le_of_equiv (copyE P).symm (rel_liftCode P)
    (treedepthLE_lift (Covers P.rel)
      (fun x y hxy => (Or.inl (Or.inl hxy) : HasseAdj P.rel x y ∨ HasseAdj P.rel y x))
      (fun x hx => irrefl_of P.rel x hx.1) h)

/-- The treedepth of the lift is at most twice the treedepth of the poset. -/
theorem td_liftCode (hP : P.IsPoset) : (liftCode P).td ≤ 2 * P.td := by
  have hmem : TreedepthLE (HasseAdj P.rel) P.td := by
    unfold PosetCode.td
    exact csInf_mem (s := {d : ℕ | TreedepthLE (HasseAdj P.rel) d})
      ⟨Fintype.card (Fin P.N), treedepthLE_card (adj := HasseAdj P.rel)⟩
  exact td_liftCode_le P hP hmem

end Code

/-! ### The lift in polynomial time -/

section Build

variable {M : CostModel} {α : Type} [Code α]

/-- The entry `(i, j)` of a list of rows, read with defaults. -/
def entry (rows : List (List Bool)) (i j : ℕ) : Bool := (rows.getD i []).getD j false

/-- The number of elements of a code, read from its data. -/
theorem pts_N : PTS M (fun P : PosetCode => P.N) :=
  ((PTS.ident.recode (g := PosetCode.toData) fun _ => rfl).comp PTS.fst).of_eq fun _ => rfl

/-- The rows of a code. -/
theorem pts_rowsOf : PTS M (fun P : PosetCode => rowsOf P.lt) :=
  ((PTS.ident.recode (g := PosetCode.toData) fun _ => rfl).comp PTS.snd).of_eq fun _ => rfl

/-- Reading an entry of computed rows at computed indices. -/
theorem pts_entry {L : α → List (List Bool)} {I J : α → ℕ} (hL : PTS M L)
    (hI : PTS M I) (hJ : PTS M J) : PTS M fun a => entry (L a) (I a) (J a) :=
  (((hL.pair hI).comp (PTS.getD [])).pair hJ).comp (PTS.getD false)

/-- Disjunction over a computed list with a computed predicate. -/
theorem pts_anyB {β : Type} [Code β] {L : α → List β} {F : α × β → Bool}
    (hL : PTS M L) (hF : PTS M fun q : α × β => F q) :
    PTS M fun a => (L a).any fun z => F (a, z) := by
  have h1 : PTS M fun q : α × List β => q.2.map fun z => F (q.1, z) :=
    PTS.map (f := F) hF
  have h2 : PTS M fun a => (L a).map fun z => F (a, z) := (PTS.ident.pair hL).comp h1
  have h3 : PTS M fun a => ((L a).map fun z => F (a, z)).any id := h2.comp PTS.any
  refine h3.of_eq fun a => ?_
  rw [List.any_map]
  rfl

/-- Whether the matrix entry `(a, b)` is a cover: it is set, and no `z < n` is strictly
between. -/
def isCoverB (rows : List (List Bool)) (n : ℕ) (a b : ℕ) : Bool :=
  entry rows a b && !(List.range n).any fun z => entry rows a z && entry rows z b

theorem entry_rowsOf (P : PosetCode) {x y : ℕ} (hx : x < P.N) (hy : y < P.N) :
    entry (rowsOf P.lt) x y = P.lt ⟨x, hx⟩ ⟨y, hy⟩ := by
  show ((rowsOf P.lt).getD x []).getD y false = _
  exact getD_rowsOf P.lt ⟨x, hx⟩ ⟨y, hy⟩

theorem isCoverB_eq (P : PosetCode) {a b : ℕ} (ha : a < P.N) (hb : b < P.N) :
    isCoverB (rowsOf P.lt) P.N a b = decide (Covers P.rel ⟨a, ha⟩ ⟨b, hb⟩) := by
  have hz : ∀ z : Fin P.N, (entry (rowsOf P.lt) a z = true ∧ entry (rowsOf P.lt) z b = true) ↔
      (P.rel ⟨a, ha⟩ z ∧ P.rel z ⟨b, hb⟩) := by
    intro z
    rw [entry_rowsOf P ha z.isLt, entry_rowsOf P z.isLt hb]
    exact ⟨fun h => h, fun h => h⟩
  refine (Bool.eq_iff_iff).2 ?_
  rw [decide_eq_true_iff]
  unfold isCoverB
  rw [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  constructor
  · rintro ⟨h1, h2⟩
    rw [entry_rowsOf P ha hb] at h1
    refine ⟨h1, ?_⟩
    intro z hz1 hzb
    obtain ⟨e1, e2⟩ := (hz z).mpr ⟨hz1, hzb⟩
    exact h2 z.val (List.mem_range.2 z.isLt) (Bool.and_eq_true_iff.2 ⟨e1, e2⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [entry_rowsOf P ha hb]
      exact h1
    intro x hx hxb
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 hxb
    have hzlt : x < P.N := List.mem_range.1 hx
    obtain ⟨hc, hd⟩ := (hz ⟨x, hzlt⟩).mp ⟨e1, e2⟩
    exact h2 ⟨x, hzlt⟩ hc hd

/-- The rows of the lift of a code, built from the rows of the code. -/
def liftRows (P : PosetCode) : List (List Bool) :=
  (List.range (2 * P.N)).map fun i =>
    (List.range (2 * P.N)).map fun j =>
      decide (i % 2 = 0) && decide (j % 2 = 1) &&
        (decide (i / 2 = j / 2) || isCoverB (rowsOf P.lt) P.N (i / 2) (j / 2))

/-- The code of a list of rows, for poset codes. -/
def posetCodeOfRows (q : ℕ × List (List Bool)) : PosetCode :=
  ⟨q.1, fun i j => (q.2.getD i []).getD j false⟩

theorem posetCodeOfRows_toData {m : ℕ} {rows : List (List Bool)} (h1 : rows.length = m)
    (h2 : ∀ r ∈ rows, r.length = m) : (posetCodeOfRows (m, rows)).toData = (m, rows) := by
  show (m, rowsOf fun i j => (rows.getD (i : ℕ) []).getD (j : ℕ) false) = (m, rows)
  exact congrArg _ (rowsOf_getD rows h1 h2)

/-- Test a cover directly in the order matrix. -/
theorem pts_isCoverB : PTS M fun q : PosetCode × ℕ × ℕ =>
    isCoverB (rowsOf q.1.lt) q.1.N q.2.1 q.2.2 := by
  -- the code, with two indices
  have hrowsQ : PTS M (fun q : PosetCode × ℕ × ℕ => rowsOf q.1.lt) := PTS.fst.comp pts_rowsOf
  have hNQ : PTS M (fun q : PosetCode × ℕ × ℕ => q.1.N) := PTS.fst.comp pts_N
  have haQ : PTS M (fun q : PosetCode × ℕ × ℕ => q.2.1) := PTS.snd.comp PTS.fst
  have hbQ : PTS M (fun q : PosetCode × ℕ × ℕ => q.2.2) := PTS.snd.comp PTS.snd
  have hentryQ : PTS M fun q : PosetCode × ℕ × ℕ => entry (rowsOf q.1.lt) q.2.1 q.2.2 :=
    pts_entry hrowsQ haQ hbQ
  have hF : PTS M fun q : (PosetCode × ℕ × ℕ) × ℕ =>
      entry (rowsOf q.1.1.lt) q.1.2.1 q.2 && entry (rowsOf q.1.1.lt) q.2 q.1.2.2 :=
    (pts_entry (PTS.fst.comp hrowsQ) (PTS.fst.comp haQ) PTS.snd).and'
      (pts_entry (PTS.fst.comp hrowsQ) PTS.snd (PTS.fst.comp hbQ))
  have hany : PTS M fun q : PosetCode × ℕ × ℕ =>
      (List.range q.1.N).any fun z => entry (rowsOf q.1.lt) q.2.1 z && entry (rowsOf q.1.lt) z q.2.2 :=
    pts_anyB (hNQ.comp PTS.range) hF
  exact hentryQ.and' (PTS.not' hany)

/-- The rows of the lift are computed in polynomial time. -/
theorem pts_liftRows : PTS M liftRows := by
  have hi2 : PTS M (fun q : (PosetCode × ℕ) × ℕ => q.1.2 / 2) :=
    (PTS.fst.comp PTS.snd).div (PTS.const 2)
  have hj2 : PTS M (fun q : (PosetCode × ℕ) × ℕ => q.2 / 2) := PTS.snd.div (PTS.const 2)
  have hisCover2 : PTS M fun q : (PosetCode × ℕ) × ℕ =>
      isCoverB (rowsOf q.1.1.lt) q.1.1.N (q.1.2 / 2) (q.2 / 2) :=
    (((PTS.fst.comp PTS.fst).pair (hi2.pair hj2)).comp pts_isCoverB).of_eq fun _ => rfl
  have hbody : PTS M fun q : (PosetCode × ℕ) × ℕ =>
      decide (q.1.2 % 2 = 0) && decide (q.2 % 2 = 1) &&
        (decide (q.1.2 / 2 = q.2 / 2) || isCoverB (rowsOf q.1.1.lt) q.1.1.N (q.1.2 / 2) (q.2 / 2)) :=
    ((PTS.eq' ((PTS.fst.comp PTS.snd).mod (PTS.const 2)) (PTS.const 0)).and'
      (PTS.eq' (PTS.snd.mod (PTS.const 2)) (PTS.const 1))).and'
      ((PTS.eq' hi2 hj2).or' hisCover2)
  have hinner : PTS M fun q : PosetCode × ℕ =>
      (List.range (2 * q.1.N)).map fun j =>
        decide (q.2 % 2 = 0) && decide (j % 2 = 1) &&
          (decide (q.2 / 2 = j / 2) || isCoverB (rowsOf q.1.lt) q.1.N (q.2 / 2) (j / 2)) :=
    PTS.map₂ (((PTS.const 2).mul (PTS.fst.comp pts_N)).comp PTS.range) hbody
  exact PTS.map₂ (((PTS.const 2).mul pts_N).comp PTS.range) hinner

/-- The code of a list of rows is computed in polynomial time. -/
theorem pts_ofRows : PTS M posetCodeOfRows := by
  have hget : PTS M fun q : ((ℕ × List (List Bool)) × ℕ) × ℕ =>
      (q.1.1.2.getD q.1.2 []).getD q.2 false :=
    ((((PTS.fst.comp PTS.fst).comp PTS.snd).pair (PTS.fst.comp PTS.snd)).comp (PTS.getD [])).pair
      PTS.snd |>.comp (PTS.getD false)
  have hinner : PTS M fun q : (ℕ × List (List Bool)) × ℕ =>
      (List.range q.1.1).map fun b => (q.1.2.getD q.2 []).getD b false :=
    PTS.map₂ ((PTS.fst.comp PTS.fst).comp PTS.range) hget
  have hrows : PTS M fun q : ℕ × List (List Bool) =>
      (List.range q.1).map fun a => (List.range q.1).map fun b => (q.2.getD a []).getD b false :=
    PTS.map₂ (PTS.fst.comp PTS.range) hinner
  refine (PTS.fst.pair hrows).recode fun q => ?_
  obtain ⟨m, rows⟩ := q
  have hlen : ((List.range m).map fun a => (List.range m).map fun b =>
      (rows.getD a []).getD b false).length = m := by simp
  have hrows' : ∀ r ∈ (List.range m).map fun a => (List.range m).map fun b =>
      (rows.getD a []).getD b false, r.length = m := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    simp
  have hsame : posetCodeOfRows (m, rows) = posetCodeOfRows (m, (List.range m).map fun a =>
      (List.range m).map fun b => (rows.getD a []).getD b false) := by
    unfold posetCodeOfRows
    congr 1
    funext i j
    have hi : (i : ℕ) < m := i.isLt
    have hj : (j : ℕ) < m := j.isLt
    show (rows.getD (i : ℕ) []).getD (j : ℕ) false = _
    simp only [List.getD_eq_getElem, List.getElem_map, List.getElem_range, hi, hj,
      List.length_map, List.length_range]
  have hinj : Function.Injective (enc : ℕ × List (List Bool) → BTree) := Code.enc_injective
  show enc ((posetCodeOfRows (m, rows)).toData) = _
  refine congrArg enc ?_
  rw [hsame, posetCodeOfRows_toData hlen hrows']

/-- **The lift of a code is the code of its built rows.** -/
theorem liftCode_eq_ofRows (P : PosetCode) :
    liftCode P = posetCodeOfRows (2 * P.N, liftRows P) := by
  have hcopy : ∀ i : Fin (2 * P.N),
      ((copyE P).symm i).2 = decide ((i : ℕ) % 2 = 1) ∧
        ((copyE P).symm i).1 = ⟨(i : ℕ) / 2, (by omega : (i : ℕ) / 2 < P.N)⟩ := by
    intro i
    have hval' : 2 * (((copyE P).symm i).1 : ℕ) + ((copyE P).symm i).2.toNat = (i : ℕ) :=
      congrArg Fin.val (Equiv.apply_symm_apply (copyE P) i)
    have hb : ((copyE P).symm i).2.toNat < 2 := by cases ((copyE P).symm i).2 <;> decide
    have hdiv : ((copyE P).symm i).2.toNat = (i : ℕ) % 2 := by omega
    have hq : (((copyE P).symm i).1 : ℕ) = (i : ℕ) / 2 := by omega
    constructor
    · cases hb2 : ((copyE P).symm i).2
      · rw [hb2, Bool.toNat_false] at hdiv
        have hz : (i : ℕ) % 2 = 0 := by omega
        simp [hz]
      · rw [hb2, Bool.toNat_true] at hdiv
        have ho : (i : ℕ) % 2 = 1 := by omega
        simp [ho]
    · exact Fin.ext hq
  have hlen : (liftRows P).length = 2 * P.N := by simp [liftRows]
  have hrows : ∀ r ∈ liftRows P, r.length = 2 * P.N := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    simp
  refine PosetCode.toData_injective ?_
  rw [posetCodeOfRows_toData hlen hrows]
  refine congrArg₂ Prod.mk (liftCode_N P) ?_
  have hl : liftRows P = rowsOf (fun i j : Fin (2 * P.N) =>
      decide ((i : ℕ) % 2 = 0) && decide ((j : ℕ) % 2 = 1) &&
        (decide ((i : ℕ) / 2 = (j : ℕ) / 2) ||
          isCoverB (rowsOf P.lt) P.N ((i : ℕ) / 2) ((j : ℕ) / 2))) := by
    unfold liftRows
    exact (rowsOf_eq_range _ (fun i j => decide (i % 2 = 0) && decide (j % 2 = 1) &&
      (decide (i / 2 = j / 2) || isCoverB (rowsOf P.lt) P.N (i / 2) (j / 2))) (fun i j => rfl)).symm
  rw [hl]
  show rowsOf (fun i j : Fin (2 * P.N) => (liftCode P).lt i j) = _
  have hfun : (fun i j : Fin (2 * P.N) => (liftCode P).lt i j) =
      (fun i j : Fin (2 * P.N) =>
        decide ((i : ℕ) % 2 = 0) && decide ((j : ℕ) % 2 = 1) &&
          (decide ((i : ℕ) / 2 = (j : ℕ) / 2) ||
            isCoverB (rowsOf P.lt) P.N ((i : ℕ) / 2) ((j : ℕ) / 2))) := by
    funext i j
    show decide (LiftRel (Covers P.rel) ((copyE P).symm i) ((copyE P).symm j)) = _
    obtain ⟨hb, hd⟩ := hcopy i
    obtain ⟨hb', hd'⟩ := hcopy j
    have hlower : decide (decide ((i : ℕ) % 2 = 1) = false) = decide ((i : ℕ) % 2 = 0) := by
      cases h : (i : ℕ) % 2 with
      | zero => simp
      | succ n =>
        have hn : n = 0 := by
          have hm : (i : ℕ) % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
        subst hn
        simp
    unfold LiftRel
    conv_rhs =>
      rw [← hlower, isCoverB_eq P ((by omega : (i : ℕ) / 2 < P.N))
        ((by omega : (j : ℕ) / 2 < P.N))]
    simp only [hb, hb', hd, hd']
    simp [Bool.and_assoc]
  rw [hfun]

/-- **The lift of a code is computed in polynomial time**, in every cost model. -/
theorem pts_liftCode : PTS M (fun P : PosetCode => liftCode P) :=
  ((((PTS.const 2).mul pts_N).pair pts_liftRows).comp pts_ofRows).of_eq (fun P => liftCode_eq_ofRows P)

end Build

end HasseJump
