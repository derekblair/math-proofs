import MathProofs.Erdos151.RamseyClassSound
import MathProofs.Erdos151.RamseyRename

/-! From a labeling to a checked configuration. A representative is a
configuration with one checked leaf. When the classes of a labeling have
the sizes that the configuration gives to its labels, every vertex carries
a label of the configuration and the class at each position has the size
of the configuration, so the facts of the labeling are a context for the
configuration, and the leaf refutes it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {A : SimpleGraph (Fin 34)}

/-- A configuration whose private groups may be empty: the blank and the labels
of at least two marks have positive sizes, and a singleton is not listed or
has any size. The size of the class of a label that is not listed is zero. -/
@[reducible] def Config.plainE (cfg : Config) : Prop :=
  cfg.labels.Nodup ∧ cfg.labels.length = cfg.sizes.length ∧
    (∀ c ∈ cfg.labels, c = ∅ ∨ (∃ a : Fin 6, c = {a}) ∨ 2 ≤ c.card) ∧
    (∅ ∈ cfg.labels) ∧
    ∀ k : Fin cfg.n, (cfg.lab k).card = 1 ∨ 0 < cfg.size k

/-- The default entry of a list is a member when the position is in range. -/
theorem List.getD_mem_of_lt {α : Type*} : ∀ (l : List α) (d : α) (k : ℕ), k < l.length →
    l.getD k d ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => List.mem_cons_self ..
  | _ :: l, d, k + 1, h => List.mem_cons_of_mem _ (getD_mem_of_lt l d k (by simpa using h))

/-- Every configuration in `plain` is in `plainE`. -/
theorem Config.plainE_of_plain {cfg : Config} (h : cfg.plain) : cfg.plainE := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro k
  by_cases hcard : (cfg.lab k).card = 1
  · exact Or.inl hcard
  · refine Or.inr ?_
    unfold Config.size
    exact h.2.2.2.2.2 _ (List.getD_mem_of_lt _ _ _ (by rw [← h.2.1]; exact k.isLt))

/-- A configuration with one leaf whose certificate the kernel has checked. -/
structure Rep where
  /-- The configuration. -/
  cfg : Config
  /-- The rows and multipliers of the leaf. -/
  leaf : List (Row cfg.n × ℤ)
  /-- The configuration is well formed; its private groups may be empty. -/
  plain : cfg.plainE
  /-- The kernel has checked the leaf. -/
  checked : Leaf.check cfg [] leaf = true

/-- The classes of a labeling have the sizes that a configuration gives
to the blank, the singletons and the labels of at least two marks. -/
structure ClassMatch (L : Fin 34 → Finset (Fin 6)) (cfg : Config) : Prop where
  /-- The size of the blank class. -/
  blank : (blank L).card = cfg.count ∅
  /-- The sizes of the private groups. -/
  group : ∀ a : Fin 6, (group L a).card = cfg.count {a}
  /-- The sizes of the classes of the other labels. -/
  multi : ∀ c : Finset (Fin 6), 2 ≤ c.card → (cls L c).card = cfg.count c

/-- Every vertex carries a label of the configuration, and the class at
each position has the size of the configuration. -/
theorem ClassMatch.ctx {cfg : Config} (plain : cfg.plainE) (h : ClassMatch L cfg)
    (rows : Rows A L) (covers : CoversBlanks A L) (seen : SeesRows A L)
    (hm : mass A univ = cfg.total) : Ctx A L cfg := by
  refine ⟨rows, covers, seen, ?_, cfg.lab_inj plain.1, ?_, hm⟩
  · intro x
    by_cases h0 : (L x).card = 0
    · have e : L x = ∅ := Finset.card_eq_zero.mp h0
      have hx : x ∈ Frozen.blank L := by
        simp only [Frozen.blank, mem_filter, mem_univ, true_and]
        rw [e]
        rfl
      obtain ⟨k, hk⟩ := cfg.count_pos (c := ∅) (by rw [← h.blank]; exact card_pos.mpr ⟨x, hx⟩)
      exact mem_image.mpr ⟨k, mem_univ _, hk.trans e.symm⟩
    · by_cases h1 : (L x).card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hx : x ∈ Frozen.group L a := by
          simp only [Frozen.group, mem_filter, mem_univ, true_and]
          rw [ha]
        obtain ⟨k, hk⟩ := cfg.count_pos (c := {a}) (by
          rw [← h.group a]; exact card_pos.mpr ⟨x, hx⟩)
        exact mem_image.mpr ⟨k, mem_univ _, hk.trans ha.symm⟩
      · obtain ⟨k, hk⟩ := cfg.count_pos (c := L x) (by
          rw [← h.multi _ (by omega)]; exact card_pos.mpr ⟨x, mem_cls.mpr rfl⟩)
        exact mem_image.mpr ⟨k, mem_univ _, hk⟩
  · intro k
    rw [← cfg.count_eq_size plain.1 k]
    rcases plain.2.2.1 _ (cfg.lab_mem k) with hE | hsing | hmulti
    · rw [hE, ← Frozen.blank_cls, h.blank]
    · obtain ⟨a, ha⟩ := hsing
      rw [ha, ← Frozen.group_cls, h.group a]
    · rw [h.multi _ hmulti]

/-- A labeling whose classes match a representative fails the frozen test:
the tree of cases is the checked leaf. -/
theorem Rep.refutes (r : Rep) (ctx : Ctx A L r.cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (res : ResidualGraph 118 134 X) (hA : A = res.graph) : False :=
  Tree.sound ctx hok res hA (.leaf r.leaf) [] rfl
    (by
      intro l hl
      have hpe := List.mem_singleton.mp hl
      subst hpe
      exact r.checked)
    (by simp)

end Erdos151
