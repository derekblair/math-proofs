module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
  #1a `KGLow.Woodall_List`: Self-contained list-cycle infrastructure, cyclic slices on `Fin n`,
  and vertex-deletion edge accounting for Woodall (1972) Theorem 4.
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- List-based representation of a simple cycle of length `≥ 3` in `F`. -/
def IsCycleList {W : Type*} (F : SimpleGraph W) (L : List W) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ L.IsChain F.Adj ∧
    ∀ h : L ≠ [], F.Adj (L.getLast h) (L.head h)

def listEnd {W : Type*} : W → List W → W
  | a, [] => a
  | _, b :: rest => listEnd b rest

lemma listEnd_eq_getLast {W : Type*} :
    ∀ (a : W) (t : List W), listEnd a t = (a :: t).getLast (List.cons_ne_nil a t)
  | _, [] => rfl
  | _, b :: rest => listEnd_eq_getLast b rest

/-- Convert a vertex list forming an `Adj`-chain into a `SimpleGraph.Walk`. -/
def listToWalk {W : Type*} {F : SimpleGraph W} :
    ∀ (a : W) (t : List W), (a :: t).IsChain F.Adj → F.Walk a (listEnd a t)
  | _, [], _ => Walk.nil
  | a, b :: rest, h =>
    have hab : F.Adj a b := (List.isChain_cons_cons.mp h).1
    have ht : (b :: rest).IsChain F.Adj := (List.isChain_cons_cons.mp h).2
    Walk.cons hab (listToWalk b rest ht)

@[simp]
lemma listToWalk_support {W : Type*} {F : SimpleGraph W} :
    ∀ (a : W) (t : List W) (h : (a :: t).IsChain F.Adj),
      (listToWalk a t h).support = a :: t
  | _, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_support b rest (List.isChain_cons_cons.mp h).2]

@[simp]
lemma listToWalk_length {W : Type*} {F : SimpleGraph W} :
    ∀ (a : W) (t : List W) (h : (a :: t).IsChain F.Adj),
      (listToWalk a t h).length = t.length
  | _, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_length b rest (List.isChain_cons_cons.mp h).2]

lemma listToWalk_isPath {W : Type*} {F : SimpleGraph W} (a : W) (t : List W)
    (h : (a :: t).IsChain F.Adj) (hnd : (a :: t).Nodup) :
    (listToWalk a t h).IsPath := by
  rw [Walk.isPath_def, listToWalk_support]
  exact hnd

/-- Convert an `IsCycleList F L` into Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem listToCycle {W : Type*} {F : SimpleGraph W} {L : List W}
    (hL : IsCycleList F L) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = L.length := by
  rcases hL with ⟨h3, hnd, hchain, hclose⟩
  match L with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | u :: v :: w :: rest =>
    have huv : F.Adj u v := (List.isChain_cons_cons.mp hchain).1
    have hvt : (v :: w :: rest).IsChain F.Adj := (List.isChain_cons_cons.mp hchain).2
    have hnd_u : u ∉ v :: w :: rest := (List.nodup_cons.mp hnd).1
    have hnd_vt : (v :: w :: rest).Nodup := (List.nodup_cons.mp hnd).2
    let q := listToWalk v (w :: rest) hvt
    have hq_path : q.IsPath := listToWalk_isPath v (w :: rest) hvt hnd_vt
    have hclose' : F.Adj (listEnd v (w :: rest)) u := by
      rw [listEnd_eq_getLast]
      exact hclose (List.cons_ne_nil u (v :: w :: rest))
    let q' := q.concat hclose'
    have hq'_path : q'.IsPath := (Walk.concat_isPath_iff hclose').mpr ⟨hq_path, by
      dsimp [q]
      rw [listToWalk_support]
      exact hnd_u⟩
    have hnot_edge : s(u, v) ∉ q'.edges := by
      simp only [q', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hmem | heq)
      · exact hnd_u (by
          have hs := q.fst_mem_support_of_mem_edges hmem
          dsimp [q] at hs
          rwa [listToWalk_support] at hs)
      · have hvr : v = listEnd v (w :: rest) ∨ v = u := by
          have hmem_uv : v ∈ s(u, v) := Sym2.mem_mk_right u v
          rw [heq, Sym2.mem_iff] at hmem_uv
          exact hmem_uv
        rcases hvr with hvr | hvu
        · rw [listEnd_eq_getLast] at hvr
          have hmem_wt : (w :: rest).getLast (List.cons_ne_nil w rest) ∈ w :: rest :=
            List.getLast_mem (List.cons_ne_nil w rest)
          have hlast_eq : (v :: w :: rest).getLast (List.cons_ne_nil v (w :: rest)) =
              (w :: rest).getLast (List.cons_ne_nil w rest) := rfl
          rw [hlast_eq] at hvr
          exact (List.nodup_cons.mp hnd_vt).1 (hvr ▸ hmem_wt)
        · exact hnd_u (hvu ▸ List.mem_cons_self)
    refine ⟨u, Walk.cons huv q', (Walk.cons_isCycle_iff q' huv).mpr ⟨hq'_path, hnot_edge⟩, ?_⟩
    simp [q', q, Walk.length_concat]

lemma walk_support_isChain {W : Type*} {F : SimpleGraph W} :
    ∀ {u v : W} (p : F.Walk u v), p.support.IsChain F.Adj
  | _, _, Walk.nil => List.IsChain.singleton _
  | _, _, Walk.cons huv q => by
    have ih := walk_support_isChain q
    cases q with
    | nil => exact List.isChain_cons_cons.mpr ⟨huv, List.IsChain.singleton _⟩
    | cons hvw r => exact List.isChain_cons_cons.mpr ⟨huv, ih⟩

/-- Extract an `IsCycleList` from Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem cycleToList {W : Type*} {F : SimpleGraph W} {u : W} {p : F.Walk u u}
    (hp : p.IsCycle) :
    ∃ L : List W, IsCycleList F L ∧ L.length = p.length := by
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ v _ huv q =>
    refine ⟨q.support, ⟨?_, ?_, walk_support_isChain q, ?_⟩, ?_⟩
    · have h3 := hp.three_le_length
      simp only [Walk.length_cons, Walk.length_support] at h3 ⊢
      exact h3
    · simpa using hp.support_nodup
    · intro _
      rw [Walk.getLast_support, Walk.head_support]
      exact huv
    · simp

lemma isChain_reverse_symm {W : Type*} (F : SimpleGraph W) :
    ∀ {L : List W}, L.IsChain F.Adj → L.reverse.IsChain F.Adj := by
  intro L hL
  rw [List.isChain_iff_getElem] at hL ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  have hlt : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hadj := hL (L.length - 1 - (i + 1)) hlt
  have hadj2 : F.Adj L[L.length - 1 - (i + 1)] L[L.length - 1 - i] := by
    simpa [h1] using hadj
  exact hadj2.symm

lemma floor_sq_div_four_sub_half (n : ℕ) :
    n * n / 4 - n / 2 = (n - 1) * (n - 1) / 4 := by
  by_cases hn0 : n = 0
  · subst hn0; decide
  let q := n / 2
  have hq : n = 2 * q ∨ n = 2 * q + 1 := by omega
  rcases hq with h2 | h2
  · have hq1 : 1 ≤ q := by omega
    have hsq : n * n = 4 * (q * q) := by
      rw [h2, Nat.mul_assoc 2 q (2 * q), Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
    have hdiv1 : n * n / 4 = q * q := by rw [hsq]; exact Nat.mul_div_right _ (by decide)
    have hdiv2 : n / 2 = q := by rw [h2]; exact Nat.mul_div_right _ (by decide)
    let q' := q - 1
    have hq_eq : q = q' + 1 := by omega
    have hm : n - 1 = 2 * q' + 1 := by omega
    have hsq2 : (n - 1) * (n - 1) = 4 * (q' * q' + q') + 1 := by
      rw [hm, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h4 : 2 * q' * (2 * q') = 4 * (q' * q') := by
        rw [Nat.mul_assoc 2 q', Nat.mul_left_comm q' 2 q', ← Nat.mul_assoc 2 2]
      omega
    have hdiv3 : (n - 1) * (n - 1) / 4 = q' * q' + q' := by rw [hsq2]; omega
    have hqq : q * q - q = q' * q' + q' := by
      rw [hq_eq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  · have hsq : n * n = 4 * (q * q + q) + 1 := by
      rw [h2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h4 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
      omega
    have hdiv1 : n * n / 4 = q * q + q := by rw [hsq]; omega
    have hdiv2 : n / 2 = q := by rw [h2]; omega
    have hm : n - 1 = 2 * q := by omega
    have hsq2 : (n - 1) * (n - 1) = 4 * (q * q) := by
      rw [hm, Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
    have hdiv3 : (n - 1) * (n - 1) / 4 = q * q := by
      rw [hsq2]; exact Nat.mul_div_right _ (by decide)
    omega

lemma card_edgeFinset_induce_ne {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (w : W) :
    (F.induce {x : W | x ≠ w}).edgeFinset.card + F.degree w = F.edgeFinset.card := by
  let E_in := F.edgeFinset.filter (fun e => w ∈ e)
  let E_out := F.edgeFinset.filter (fun e => w ∉ e)
  have hpart : E_in.card + E_out.card = F.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (s := F.edgeFinset) (p := fun e => w ∈ e)
  have h_in : E_in.card = F.degree w := by
    have himg : E_in = (F.neighborFinset w).image (fun y => s(w, y)) := by
      ext e
      simp only [E_in, Finset.mem_filter, F.mem_edgeFinset, Finset.mem_image, F.mem_neighborFinset]
      constructor
      · rintro ⟨he, hw⟩
        rcases e with ⟨a, b⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨b, he, rfl⟩
        · exact ⟨a, he.symm, Sym2.eq_swap⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, Sym2.mem_mk_left w y⟩
    have hinj : Function.Injective (fun y : W => s(w, y)) := by
      intro y₁ y₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [himg, Finset.card_image_of_injective _ hinj, F.card_neighborFinset_eq_degree]
  have h_out : E_out.card = (F.induce {x : W | x ≠ w}).edgeFinset.card := by
    let emb : Sym2 {x : W // x ≠ w} ↪ Sym2 W :=
      ⟨Sym2.map Subtype.val, fun x y h => by
        rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
        simp only [Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2]; exact Sym2.eq_swap⟩
    have himg : E_out = (F.induce {x : W | x ≠ w}).edgeFinset.map emb := by
      ext e
      simp only [E_out, Finset.mem_filter, F.mem_edgeFinset, Finset.mem_map]
      constructor
      · rintro ⟨he, hnot⟩
        rcases e with ⟨a, b⟩
        have ha : a ≠ w := fun h => hnot (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ w := fun h => hnot (h ▸ Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]; exact he
      · rintro ⟨e', he', rfl⟩
        rcases e' with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        rw [SimpleGraph.mem_edgeFinset] at he'
        refine ⟨he', fun hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with h | h
        · exact ha h.symm
        · exact hb h.symm
    rw [himg, Finset.card_map]
  omega

def succFin (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

lemma succFin_injective (n : ℕ) (hn : 0 < n) : Function.Injective (succFin n hn) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp [succFin] at hv
  apply Fin.ext
  by_cases ha : a.1 + 1 < n <;> by_cases hb : b.1 + 1 < n
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · have hb_eq : b.1 + 1 = n := by omega
    rw [Nat.mod_eq_of_lt ha, hb_eq, Nat.mod_self] at hv; omega
  · have ha_eq : a.1 + 1 = n := by omega
    rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
  · omega

def cycSlice {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W) (start len : ℕ) : List W :=
  (List.range len).map (fun t => v ⟨(start + t) % n, Nat.mod_lt _ hn⟩)

lemma cycSlice_length {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W) (start len : ℕ) :
    (cycSlice hn v start len).length = len := by
  simp [cycSlice]

private lemma mod_add_eq_of_le {n start a b : ℕ} (hab : a ≤ b) (hlt : b - a < n)
    (heq : (start + a) % n = (start + b) % n) : a = b := by
  have hq : (start + a) / n ≤ (start + b) / n := Nat.div_le_div_right (by omega)
  have h1 := Nat.div_add_mod (start + a) n
  have h2 := Nat.div_add_mod (start + b) n
  have hdiff : b - a = n * ((start + b) / n - (start + a) / n) := by
    rw [Nat.mul_sub]; omega
  by_contra hne
  have hpos : 0 < (start + b) / n - (start + a) / n := by
    by_contra hz
    have : (start + b) / n - (start + a) / n = 0 := by omega
    rw [this, Nat.mul_zero] at hdiff; omega
  have hge : n ≤ b - a := by rw [hdiff]; exact Nat.le_mul_of_pos_right n hpos
  omega

lemma mod_add_inj_of_lt {n start t₁ t₂ : ℕ} (h₁ : t₁ < n) (h₂ : t₂ < n)
    (heq : (start + t₁) % n = (start + t₂) % n) : t₁ = t₂ := by
  rcases le_total t₁ t₂ with h | h
  · exact mod_add_eq_of_le h (by omega) heq
  · exact (mod_add_eq_of_le h (by omega) heq.symm).symm

lemma cycSlice_nodup {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W)
    (hv : Function.Injective v) (start len : ℕ) (hlen : len ≤ n) :
    (cycSlice hn v start len).Nodup := by
  rw [cycSlice, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' : t₁ < len := List.mem_range.mp ht₁
  have ht₂' : t₂ < len := List.mem_range.mp ht₂
  have hfin := congrArg Fin.val (hv heq)
  dsimp at hfin
  exact mod_add_inj_of_lt (lt_of_lt_of_le ht₁' hlen) (lt_of_lt_of_le ht₂' hlen) hfin

lemma cycSlice_isChain {W : Type*} {F : SimpleGraph W} {n : ℕ} (hn : 0 < n) (v : Fin n → W)
    (hadj : ∀ i : Fin n, F.Adj (v i) (v (succFin n hn i))) (start len : ℕ) :
    (cycSlice hn v start len).IsChain F.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycSlice, List.length_map, List.length_range] at hi
  simp only [cycSlice, List.getElem_map, List.getElem_range]
  have hsucc : (⟨(start + (i + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      succFin n hn ⟨(start + i) % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    dsimp [succFin]
    rw [← Nat.add_assoc, Nat.add_mod ((start + i) % n) 1 n]
    simp
  rw [hsucc]
  exact hadj ⟨(start + i) % n, Nat.mod_lt _ hn⟩

lemma cycSlice_head {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W) (start m : ℕ)
    (h : cycSlice hn v start (m + 1) ≠ []) :
    (cycSlice hn v start (m + 1)).head h = v ⟨start % n, Nat.mod_lt _ hn⟩ := by
  rw [List.head_eq_getElem]; simp [cycSlice]

lemma cycSlice_getLast {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W) (start m : ℕ)
    (h : cycSlice hn v start (m + 1) ≠ []) :
    (cycSlice hn v start (m + 1)).getLast h = v ⟨(start + m) % n, Nat.mod_lt _ hn⟩ := by
  rw [List.getLast_eq_getElem]; simp [cycSlice]

lemma mem_cycSlice {W : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → W) (start len : ℕ) (x : W) :
    x ∈ cycSlice hn v start len ↔ ∃ t < len, v ⟨(start + t) % n, Nat.mod_lt _ hn⟩ = x := by
  simp [cycSlice]

/-- Indexing `Fin L.length → W` of an `IsCycleList F L`. -/
def cycleVert {W : Type*} (L : List W) (i : Fin L.length) : W := L[i.1]

lemma cycleVert_injective {W : Type*} {F : SimpleGraph W} {L : List W} (hL : IsCycleList F L) :
    Function.Injective (cycleVert L) :=
  List.nodup_iff_injective_getElem.mp hL.2.1

lemma cycleVert_adj_succ {W : Type*} {F : SimpleGraph W} {L : List W} (hL : IsCycleList F L)
    (i : Fin L.length) :
    F.Adj (cycleVert L i) (cycleVert L (succFin L.length (by have := hL.1; omega) i)) := by
  have h3 := hL.1
  by_cases hi : i.1 + 1 < L.length
  · have hch := List.isChain_iff_getElem.mp hL.2.2.1 i.1 hi
    have hs : (succFin L.length (by omega) i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
    simpa [cycleVert, hs] using hch
  · have hi_eq : i.1 = L.length - 1 := by omega
    have hs : (succFin L.length (by omega) i).1 = 0 := by
      dsimp [succFin]; rw [hi_eq, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    have hne : L ≠ [] := by intro h; simp [h] at h3
    have hgl : L.getLast hne = cycleVert L i := by
      rw [List.getLast_eq_getElem]; simp [cycleVert, hi_eq]
    have hhd : L.head hne = cycleVert L (succFin L.length (by omega) i) := by
      rw [List.head_eq_getElem]; simp [cycleVert, hs]
    rw [← hgl, ← hhd]
    exact hL.2.2.2 hne

end

end KGLow
