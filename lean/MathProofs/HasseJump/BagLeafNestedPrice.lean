import MathProofs.HasseJump.BagLeafNested
import MathProofs.HasseJump.BagLeafNestedFlow
import MathProofs.HasseJump.BagLeafPriceFlow

/-! # Reading the extremal ordered separation from one price computation

At empty mask, an input port in the shore requires first-side membership.
An output port excludes second-side membership, so its name must also
be in the first side. Conversely every ordered separation has a shore
whose capacity equals the order. The least shore thus gives the least
separation among the minimizers, with no second optimization.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {D S E F : Area n}
  {s : Cut n} {T U : Finset (Guide.Port n)}

def pack (s : Cut n) : Finset (Guide.Port n) :=
  insert source (s.1.image pin ∪ (univ \ s.2).image pout)

def readCut (T : Finset (Guide.Port n)) : Cut n :=
  (univ.filter fun x => pin x ∈ T ∨ pout x ∈ T,
   univ.filter fun x => pout x ∉ T)

theorem pin_pack (s : Cut n) (x : Fin n) : pin x ∈ pack s ↔ x ∈ s.1 := by
  simp [pack,source,pin,pout]

theorem pout_pack (s : Cut n) (x : Fin n) : pout x ∈ pack s ↔ x ∉ s.2 := by
  simp [pack,source,pin,pout]

theorem read_pack (h : Sep G s) : readCut (pack s) = s := by
  apply Prod.ext
  · ext x
    have m := h.cover x
    simp only [readCut,mem_filter,mem_univ,pin_pack,pout_pack]
    tauto
  ext x
  simp [readCut,pout_pack]

theorem read_mono (sub : T ⊆ U) : Below (readCut T) (readCut U) := by
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.imp
      (fun p => sub p) (fun p => sub p)⟩
  exact fun _ hx => mem_filter.mpr ⟨mem_univ _,fun p => (mem_filter.mp hx).2 (sub p)⟩

theorem read_deleted (T : Finset (Guide.Port n)) :
    (readCut T).1 ∩ (readCut T).2 = deleted ∅ T := by
  ext x
  simp only [readCut,deleted,inputs,outputs,mem_sdiff,mem_inter,mem_filter,mem_univ,
    notMem_empty]
  tauto

theorem Fits.pack_cut (h : Fits G (D \ S) (univ \ D) s) :
    source ∈ pack s ∧ sink ∉ pack s ∧ Flow.cap (pack s) (net G D S ∅) = cost s := by
  have z : Flow.cap (pack s) (high G D S ∅) = 0 := by
    refine high_zero.mpr ⟨fun x hx _ => (pin_pack s x).mpr
      (h.left (mem_sdiff.mp hx).1),?_,?_⟩
    · exact fun x hx p => ((pout_pack s x).mp p (h.right (mem_sdiff.mp hx).1)).elim
    exact fun x y _ _ e p => (pin_pack s y).mpr
      ((h.sep.edge x y e).resolve_left ((pout_pack s x).mp p))
  refine ⟨mem_insert_self _ _,by simp [pack,source,sink,pin,pout],?_⟩
  rw [capacity z, ← read_deleted, read_pack h.sep, cost]

theorem read_fits (start : source ∈ T) (finish : sink ∉ T)
    (low : Flow.cap T (net G D S ∅) ≤ n) :
    Fits G (D \ S) (univ \ D) (readCut T) := by
  have z : Flow.cap T (high G D S ∅) = 0 := by
    rw [net,Flow.cap_append,cap_repeatArcs] at low
    by_contra bad
    have ge := Nat.mul_le_mul_left (n+1) (Nat.one_le_iff_ne_zero.mpr bad)
    rw [mul_one] at ge
    omega
  obtain ⟨feed,drain,edge⟩ := high_zero.mp z
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    by_cases p : pout x ∈ T
    · exact .inl (mem_filter.mpr ⟨mem_univ _,.inr p⟩)
    exact .inr (mem_filter.mpr ⟨mem_univ _,p⟩)
  · intro x y e
    by_cases p : pout x ∈ T
    · exact .inr (mem_filter.mpr ⟨mem_univ _,.inl (edge x y (by simp) (by simp) e p)⟩)
    exact .inl (mem_filter.mpr ⟨mem_univ _,p⟩)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,.inl (feed x (mem_sdiff.mpr ⟨hx,notMem_empty _⟩) start)⟩
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,fun p =>
    finish (drain x (mem_sdiff.mpr ⟨hx,notMem_empty _⟩) p)⟩

def choose (G : Fin n → Fin n → Bool) (D S : Area n) : Cut n :=
  readCut ((Price.run G D S ∅).1.getD ∅)

theorem choose_deleted (G : Fin n → Fin n → Bool) (D S : Area n) :
    (choose G D S).1 ∩ (choose G D S).2 = witness G D S ∅ :=
  read_deleted _

theorem choose_cost (G : Fin n → Fin n → Bool) (D S : Area n) :
    cost (choose G D S) = price G D S ∅ := by
  rw [cost,choose_deleted]
  exact (optimum G D S ∅).2.2.1

/-- The usual budget of n+1 searches suffices for the extremal choice. -/
theorem choose_first (G : Fin n → Fin n → Bool) (D S : Area n) :
    First G (D \ S) (univ \ D) (choose G D S) := by
  have trivialCut : Fits G (D \ S) (univ \ D) (univ,univ) :=
    ⟨⟨fun _ => .inl (mem_univ _),fun _ _ _ => .inl (mem_univ _)⟩,
      subset_univ _,subset_univ _⟩
  obtain ⟨a,b,c⟩ := trivialCut.pack_cut
  have bound : Flow.cap (pack (univ,univ)) (net G D S ∅) ≤ n := by
    rw [c]
    simp [cost]
  have ok := (Flow.run_spec source sink (n+1) (net G D S ∅)).1
  unfold choose Price.run
  cases e : (Flow.run source sink (n+1) (net G D S ∅)).1 with
  | none =>
    rw [e] at ok
    obtain ⟨_,low⟩ := ok
    exact (Nat.not_succ_le_self n ((low _ a b).trans bound)).elim
  | some T =>
    rw [e] at ok
    obtain ⟨hs,hd,_,low⟩ := ok
    have small := (low _ a b).trans bound
    have fits := read_fits hs hd small
    have eq : cost (readCut T) = Flow.cap T (net G D S ∅) := by
      rw [cost,read_deleted]
      exact (decode hs hd small).2.2
    refine ⟨⟨fits,fun t ht => ?_⟩,fun t ht => ?_⟩
    · obtain ⟨i,j,k⟩ := ht.pack_cut
      exact (eq.le.trans (low _ i j)).trans k.le
    obtain ⟨i,j,k⟩ := ht.fits.pack_cut
    have le := k.le.trans ((ht.low _ fits).trans eq.le)
    have rel := read_mono (Flow.run_least i j e le)
    rw [read_pack ht.fits.sep] at rel
    exact rel

theorem choose_nested (G : Fin n → Fin n → Bool) (l : D \ S ⊆ E \ F) (r : D ⊆ E) :
    Below (choose G D S) (choose G E F) :=
  (choose_first G D S).nested (choose_first G E F).opt l
    (fun _ m => mem_sdiff.mpr ⟨mem_univ _,fun x => (mem_sdiff.mp m).2 (r x)⟩)

theorem choose_opposite (sym : ∀ x y, G x y = G y x)
    (l : D \ S ⊆ univ \ E) (r : E \ F ⊆ univ \ D) :
    Below (choose G D S) (choose G E F).swap :=
  (choose_first G D S).opposite (choose_first G E F).opt sym l r

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
