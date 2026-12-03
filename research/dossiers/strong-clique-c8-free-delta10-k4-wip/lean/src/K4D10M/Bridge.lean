module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Fintype
public import K4D10M.Cyc8
public import K4D10S.ChordSound

/-!
K4D10M.Bridge — from a Mathlib graph on `Fin n` to the Bool adjacency `gOf` used by the CH certificates
(native, Neon review pending).
* `gOf G` is symmetric and loopless; `¬ cycleGraph 8 ⊑ G → C8free n (gOf G)`; `4 ≤ G.degree v → hdeg`.
* `relabel`: if `cycleGraph L ⊑ G` (3 ≤ L ≤ n) there is a graph `G'` on `Fin n` with a copy into `G` (so it inherits
  C8-freeness), min degree ≥ that of `G`, and `gOf G' i ((i+1) % L) = true` for all `i < L`.
-/

public section

namespace K4D10M
open SimpleGraph K4D10S.CS

variable {n : ℕ}

noncomputable def gOf (G : SimpleGraph (Fin n)) (a b : ℕ) : Bool := by
  classical
  exact if h : a < n ∧ b < n then decide (G.Adj ⟨a, h.1⟩ ⟨b, h.2⟩) else false

theorem gOf_true (G : SimpleGraph (Fin n)) {a b : ℕ} :
    gOf G a b = true ↔ ∃ h : a < n ∧ b < n, G.Adj ⟨a, h.1⟩ ⟨b, h.2⟩ := by
  classical
  unfold gOf
  split_ifs with h
  · simp [h]
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h', _⟩; exact h h'

theorem gOf_symm (G : SimpleGraph (Fin n)) (a b : ℕ) : gOf G a b = gOf G b a := by
  apply Bool.eq_iff_iff.mpr
  rw [gOf_true, gOf_true]
  constructor
  · rintro ⟨h, hA⟩; exact ⟨⟨h.2, h.1⟩, hA.symm⟩
  · rintro ⟨h, hA⟩; exact ⟨⟨h.2, h.1⟩, hA.symm⟩

theorem gOf_loop (G : SimpleGraph (Fin n)) (a : ℕ) : gOf G a a = false := by
  cases e : gOf G a a with
  | false => rfl
  | true => obtain ⟨_, hA⟩ := (gOf_true G).1 e; exact (G.irrefl hA).elim

theorem nodup_of_nodupB : ∀ c : List ℕ, nodupB c = true → c.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    have h' : (!t.contains x && nodupB t) = true := h
    rw [Bool.and_eq_true] at h'
    refine List.nodup_cons.2 ⟨?_, nodup_of_nodupB t h'.2⟩
    intro hx
    have : t.contains x = true := List.contains_iff_mem.mpr hx
    rw [this] at h'; exact absurd h'.1 (by decide)

theorem getD_eq_get (c : List ℕ) (i : ℕ) (h : i < c.length) : c.getD i 0 = c[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem c8free_of (G : SimpleGraph (Fin n)) (hfree : ¬ cycleGraph 8 ⊑ G) : C8free n (gOf G) := by
  intro c hl hnd hlt hadj
  have hnd' := nodup_of_nodupB c hnd
  have hcl : ∀ i, i < 8 → c.getD i 0 < n := fun i hi => by
    rw [getD_eq_get c i (by omega)]; exact hlt _ (List.getElem_mem _)
  let v : Fin 8 → Fin n := fun i => ⟨c.getD i 0, hcl i i.2⟩
  have hv : Function.Injective v := by
    intro i j hij
    have h1 : c.getD i 0 = c.getD j 0 := congrArg Fin.val hij
    rw [getD_eq_get c _ (by omega), getD_eq_get c _ (by omega)] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').1 h1)
  have hA : ∀ i : Fin 8, ∀ j : Fin 8, j.val = (i.val + 1) % 8 → G.Adj (v i) (v j) := by
    intro i j hj
    obtain ⟨_, h⟩ := (gOf_true G).1 (hadj i.val i.2)
    have : v j = ⟨c.getD ((i.val + 1) % 8) 0, hcl _ (Nat.mod_lt _ (by decide))⟩ := by
      simp only [v, hj]
    rw [this]; exact h
  obtain ⟨u, p, hp, hlen⟩ := c8_of_eight G v hv (hA 0 1 rfl) (hA 1 2 rfl) (hA 2 3 rfl) (hA 3 4 rfl)
    (hA 4 5 rfl) (hA 5 6 rfl) (hA 6 7 rfl) (hA 7 0 rfl)
  exact hfree ((cycleGraph_isContained_iff (by decide)).2 ⟨u, p, hp, hlen⟩)

theorem len_filter_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ((Finset.range n).filter (fun w => p w = true)).card := by
  have hnd : ((List.range n).filter p).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext w; simp [List.mem_range]

theorem hdeg_of (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hδ : ∀ v, 4 ≤ G.degree v) :
    ∀ v, v < n → 4 ≤ ((List.range n).filter (gOf G v)).length := by
  intro v hv
  rw [len_filter_range]
  refine le_trans (hδ ⟨v, hv⟩) ?_
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w => w.val) ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨w.2, (gOf_true G).2 ⟨⟨hv, w.2⟩, ?_⟩⟩
    simpa using (mem_neighborFinset G _ w).1 hw
  · intro a _ b _ h; exact Fin.ext h

theorem cyc_adj_succ (L : ℕ) (hL : 3 ≤ L) (i : ℕ) (hi : i < L) :
    (cycleGraph L).Adj ⟨i, hi⟩ ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  rw [cycleGraph_adj']
  right
  rw [Fin.sub_def]
  simp only
  rcases Nat.lt_or_ge (i + 1) L with h | h
  · rw [Nat.mod_eq_of_lt h]
    have : L - i + (i + 1) = L + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h' : i + 1 = L := by omega
    rw [h', Nat.mod_self]
    have : L - i + 0 = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- relabel so that a copy of `cycleGraph L` sits on `0, 1, …, L−1`, in the Bool form used by the certificates -/
theorem relabel_g (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hδ : ∀ v, 4 ≤ G.degree v)
    (hfree : ¬ cycleGraph 8 ⊑ G) (L : ℕ) (hL3 : 3 ≤ L) (hLn : L ≤ n) (hc : cycleGraph L ⊑ G) :
    ∃ g : ℕ → ℕ → Bool, (∀ a b, g a b = g b a) ∧ (∀ a, g a a = false) ∧
      (∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length) ∧ C8free n g ∧
      (∀ i, i < L → g i ((i + 1) % L) = true) := by
  classical
  obtain ⟨f⟩ := hc
  let F : Fin L → Fin n := fun i => f i
  have hF : Function.Injective F := f.injective
  let e1 : {x : Fin n // x.val < L} ≃ Fin L :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, i.2⟩
      left_inv := fun x => by rfl
      right_inv := fun i => by rfl }
  let e : {x : Fin n // x.val < L} ≃ {y : Fin n // y ∈ Set.range F} := e1.trans (Equiv.ofInjective F hF)
  let σ : Equiv.Perm (Fin n) := Equiv.extendSubtype e
  have hσ : ∀ i (hi : i < L), σ ⟨i, by omega⟩ = F ⟨i, hi⟩ := by
    intro i hi
    have := Equiv.extendSubtype_apply_of_mem e ⟨i, by omega⟩ hi
    rw [show σ ⟨i, by omega⟩ = (e ⟨⟨i, by omega⟩, hi⟩ : Fin n) from this]
    rfl
  let G' : SimpleGraph (Fin n) := G.comap σ
  have hcopy : G' ⊑ G := ⟨⟨⟨σ, fun h => h⟩, σ.injective⟩⟩
  have hfree' : ¬ cycleGraph 8 ⊑ G' := fun h => hfree (h.trans hcopy)
  have hδ' : ∀ v, 4 ≤ G'.degree v := by
    intro v
    refine le_trans (hδ (σ v)) ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => σ.symm w) ?_ ?_
    · intro w hw
      have hw' : G.Adj (σ v) w := (mem_neighborFinset G _ w).1 hw
      show σ.symm w ∈ G'.neighborFinset v
      rw [mem_neighborFinset]
      show G.Adj (σ v) (σ (σ.symm w))
      simpa using hw'
    · intro a _ b _ h; exact σ.symm.injective h
  refine ⟨gOf G', gOf_symm G', gOf_loop G', hdeg_of G' hδ', c8free_of G' hfree', ?_⟩
  intro i hi
  refine (gOf_true G').2 ⟨⟨by omega, by have := Nat.mod_lt (i + 1) (show 0 < L by omega); omega⟩, ?_⟩
  show G.Adj (σ ⟨i, _⟩) (σ ⟨(i + 1) % L, _⟩)
  rw [hσ i hi, hσ ((i + 1) % L) (Nat.mod_lt _ (by omega))]
  exact f.toHom.map_adj (cyc_adj_succ L hL3 i hi)

end K4D10M
