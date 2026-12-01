
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

namespace TriangleLift

theorem flat_head {V W : Type*} (B : V → List W) (f : V → W)
    (hf : ∀ v, (B v).head? = some (f v)) (L : List V) :
    (L.flatMap B).head? = (L.head?).map f := by
  cases L with
  | nil => rfl
  | cons v l => simp [List.flatMap_cons,List.head?_append,hf]

theorem flat_last {V W : Type*} (B : V → List W) (f : V → W)
    (hf : ∀ v, (B v).getLast? = some (f v)) (L : List V) :
    (L.flatMap B).getLast? = (L.getLast?).map f := by
  induction L with
  | nil => rfl
  | cons v l ih =>
    simp only [List.flatMap_cons,List.getLast?_append,hf,ih]
    cases l with
    | nil => simp
    | cons w l =>
      rw [List.getLast?_eq_some_getLast (by simp : w :: l ≠ [])]
      rfl

theorem flat_chain {V W : Type*} {R : W → W → Prop}
    (B : V → List W) (first last : V → W)
    (hf : ∀ v, (B v).head? = some (first v))
    (hl : ∀ v, (B v).getLast? = some (last v))
    (hc : ∀ v, (B v).IsChain R) (L : List V)
    (hL : L.IsChain (fun v w => R (last v) (first w))) :
    (L.flatMap B).IsChain R := by
  induction L with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hcross,htail⟩ := List.isChain_cons.mp hL
    rw [List.flatMap_cons,List.isChain_append]
    refine ⟨hc v, ih htail, ?_⟩
    rw [hl,flat_head B first hf]
    intro x hx y hy
    have e : last v = x := by simpa using hx
    subst x
    obtain ⟨w,hw,rfl⟩ := Option.mem_map.mp hy
    exact hcross w hw

/-- A simple cyclic word; the links are successive pairs plus the last-to-first pair. -/
def CycleWord {V : Type*} (A : V → V → Prop) (l : List V) : Prop :=
  3 ≤ l.length ∧ l.Nodup ∧ l.IsChain A ∧ ∀ u ∈ l.getLast?, ∀ v ∈ l.head?, A u v

/-- The model has three seats per core vertex; unused seats at unmarked vertices are isolated
when the incident ports are zero. External edges use the prescribed port at each end. -/
def TruncArc {V : Type*} (A : V → V → Prop) (M : V → Bool)
    (port : V → V → Fin 3) (x y : V × Fin 3) : Prop :=
  (x.1 = y.1 ∧ M x.1 = true ∧ x.2 ≠ y.2) ∨
    (A x.1 y.1 ∧ x.2 = port x.1 y.1 ∧ y.2 = port y.1 x.1)

end TriangleLift

namespace TriangleLift

def third (i o : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ o ≠ 0 then 0 else if i ≠ 1 ∧ o ≠ 1 then 1 else 2

theorem third_ne (i o : Fin 3) : third i o ≠ i ∧ third i o ≠ o := by
  fin_cases i <;> fin_cases o <;> decide

def block {V : Type*} (M D : V → Bool) (I O : V → Fin 3) (v : V) : List (V × Fin 3) :=
  if M v then
    if D v then [(v,I v),(v,third (I v) (O v)),(v,O v)] else [(v,I v),(v,O v)]
  else [(v,I v)]

theorem block_head {V : Type*} (M D : V → Bool) (I O : V → Fin 3) (v : V) :
    (block M D I O v).head? = some (v,I v) := by
  unfold block
  split <;> (try split) <;> rfl

theorem block_last {V : Type*} (M D : V → Bool) (I O : V → Fin 3) (v : V)
    (h : M v = false → I v = O v) :
    (block M D I O v).getLast? = some (v,O v) := by
  unfold block
  cases hm : M v with
  | false => simp [hm,h]
  | true => cases hd : D v <;> simp_all

theorem block_first_coord {V : Type*} (M D : V → Bool) (I O : V → Fin 3)
    {v : V} {x : V × Fin 3} (h : x ∈ block M D I O v) : x.1 = v := by
  unfold block at h
  split at h <;> (try split at h) <;> simp at h
  · rcases h with h | h | h <;> exact congrArg Prod.fst h
  · rcases h with h | h <;> exact congrArg Prod.fst h
  · exact congrArg Prod.fst h

theorem block_good {V : Type*} (A : V → V → Prop) (M D : V → Bool)
    (port : V → V → Fin 3) (I O : V → Fin 3) (v : V) (hne : M v = true → I v ≠ O v) :
    (block M D I O v).Nodup ∧ (block M D I O v).IsChain (TruncArc A M port) := by
  have ht := third_ne (I v) (O v)
  by_cases hm : M v = true
  · have hio := hne hm
    by_cases hd : D v = true
    · simp only [block, hm, hd]
      constructor
      · simp [hio,ht.1.symm,ht.2]
      · simp [TruncArc,hm,ht.1.symm,ht.2]
    · simp only [block,hm,ite_eq_right hd]
      constructor
      · simp [hio]
      · simp [TruncArc,hm,hio]
  · simp [block,hm]

end TriangleLift

namespace TriangleLift

theorem flat_block_length {V : Type*} (M D : V → Bool) (I O : V → Fin 3)
    (l : List V) (hD : ∀ v, D v = true → M v = true) :
    (l.flatMap (block M D I O)).length = l.length + l.countP M + l.countP D := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hv := hD v
    rw [List.flatMap_cons,List.length_append,ih]
    cases hm : M v <;> cases hd : D v <;>
      simp [block,hm,hd] at hv ⊢ <;> omega

theorem countP_eq_card {V : Type*} [DecidableEq V] (l : List V) (h : l.Nodup)
    (M : V → Bool) : l.countP M = (l.toFinset.filter fun v => M v = true).card := by
  rw [← List.toFinset_filter,List.countP_eq_length_filter,List.toFinset_card_of_nodup (h.filter M)]

/-- Exact truncation step for a core cycle with labeled incoming and outgoing ports.
Every integer in the interval occurs as a simple cycle in the actual expanded adjacency. -/
theorem lift_interval {V : Type*} [DecidableEq V]
    (A : V → V → Prop) (M : V → Bool) (port : V → V → Fin 3)
    (I O : V → Fin 3) (L : List V)
    (hinout : ∀ v, M v = false → I v = O v)
    (hne : ∀ v, M v = true → I v ≠ O v)
    (hL : CycleWord (fun v w => A v w ∧ O v = port v w ∧ I w = port w v) L)
    (k : ℕ) (hk : k ≤ L.countP M) :
    ∃ W : List (V × Fin 3), CycleWord (TruncArc A M port) W ∧
      W.length = L.length + L.countP M + k := by
  classical
  obtain ⟨hlen,hn,hchain,hclose⟩ := hL
  rw [countP_eq_card L hn M] at hk
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq hk
  let D (v : V) := decide (v ∈ T)
  have hd (v : V) (h : D v = true) : M v = true :=
    (Finset.mem_filter.mp (hT (of_decide_eq_true h))).2
  let B := block M D I O
  let W := L.flatMap B
  have hDC : L.countP D = k := by
    rw [countP_eq_card L hn]
    have he : (L.toFinset.filter fun v => D v = true) = T := by
      ext v
      simp only [Finset.mem_filter,D,decide_eq_true_eq]
      exact ⟨And.right,fun hv => ⟨(Finset.mem_filter.mp (hT hv)).1,hv⟩⟩
    rwa [he]
  have hlen' : W.length = L.length + L.countP M + k := by
    rw [show W = L.flatMap (block M D I O) from rfl,flat_block_length M D I O L hd,hDC]
  have hB (v : V) := block_good A M D port I O v (hne v)
  have hWn : W.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (hB v).1, ?_⟩
    apply hn.imp
    intro u v hne z hu hv
    exact hne ((block_first_coord M D I O hu).symm.trans (block_first_coord M D I O hv))
  let first (v : V) := (v,I v)
  let last (v : V) := (v,O v)
  have hf (v : V) : (B v).head? = some (first v) := block_head M D I O v
  have hl (v : V) : (B v).getLast? = some (last v) := block_last M D I O v (hinout v)
  have extArc {v w : V} (h : A v w ∧ O v = port v w ∧ I w = port w v) :
      TruncArc A M port (last v) (first w) := Or.inr h
  refine ⟨W,⟨by omega,hWn,flat_chain B first last hf hl (fun v => (hB v).2) L
    (hchain.imp (fun {_ _} h => extArc h)),?_⟩,hlen'⟩
  change ∀ x ∈ (L.flatMap B).getLast?, ∀ y ∈ (L.flatMap B).head?, _
  rw [flat_last B last hl,flat_head B first hf]
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Option.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hy
  exact extArc (hclose u hu v hv)

#print axioms lift_interval
end TriangleLift

