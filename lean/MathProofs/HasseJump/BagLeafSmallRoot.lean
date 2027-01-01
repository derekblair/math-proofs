import MathProofs.HasseJump.BagLeafReadPieces
import MathProofs.HasseJump.BagLeafFast

/-! # Small-bag recovery with a required interface

The forward test and the reader share a single directory. The reader
accepts arbitrary partial queries and also implements the local search
used at each guide bag.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B F : Area n} {g : GuideTree n}

structure Reader (n : ℕ) where
  test : Query n
  read : Area n → Area n → GuideTree n

def Reader.Sound (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (H : Reader n) :=
  Correct G U k H.test ∧ ∀ B F, H.test B F = true →
    Branch G U k (B,F) (H.read B F) ∧ forks (H.read B F) ≤ (F \ B).card

def reader (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : Reader n :=
  let T := readLayer G U k U.card
  ⟨query G U k T.keys,assembleRow G U T⟩

theorem reader_test (sym : ∀ x y, G x y = G y x) :
    (reader G U k).test = oracle G U k := by
  simp only [reader,(readLayer_spec (U := U) (k := k) sym U.card).1,oracle]

theorem reader_sound (sym : ∀ x y, G x y = G y x) : Reader.Sound G U k (reader G U k) := by
  rw [Reader.Sound,reader_test sym]
  exact ⟨oracle_correct sym,fun _ _ pass => assembleRow_spec sym (readLayer_spec sym _) pass⟩

def smallRoot (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) : Option (GuideTree n) :=
  let H := reader G U k
  let good := (smallBags U k).filter fun W => A ⊆ W ∧ H.test W U = true
  (pickPair (good.image fun W => (W,U))).map fun v => H.read v.1 U

theorem smallRoot_result (sym : ∀ x y, G x y = G y x)
    (h : smallRoot G U A k = some g) :
    (g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ A ⊆ g.bag) ∧
    forks g ≤ (U \ g.bag).card := by
  obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨W,m,rfl⟩ := mem_image.mp (pickPair_some e)
  obtain ⟨_,a,b⟩ := mem_filter.mp m
  obtain ⟨⟨w,valid,eq⟩,cost⟩ := (reader_sound sym).2 W U b
  obtain ⟨bag,names⟩ := Prod.mk.inj eq
  exact ⟨⟨valid.2.1,names.symm,valid.covers sym,w,bag ▸ a⟩,by rw [← bag]; exact cost⟩

theorem smallRoot_some (sym : ∀ x y, G x y = G y x) (h : smallRoot G U A k = some g) :
    g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ A ⊆ g.bag :=
  (smallRoot_result sym h).1

theorem smallRoot_exists (sym : ∀ x y, G x y = G y x) (l : g.Linked) (all : g.names = U)
    (c : g.Covers G) (w : Small k g) (a : A ⊆ g.bag) :
    ∃ t, smallRoot G U A k = some t := by
  have m := (full_branch sym).mpr ⟨g,l,all,c,w,rfl⟩
  let H := reader G U k
  let good := (smallBags U k).filter fun W => A ⊆ W ∧ H.test W U = true
  have hit : g.bag ∈ good :=
    mem_filter.mpr ⟨mem_smallBags.mpr ⟨g.bag_subset_names.trans all.le,
      w g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags])⟩,a,
      ((reader_sound sym).1 g.bag U).mpr m⟩
  change ∃ t, (pickPair (good.image fun W => (W,U))).map (fun v => H.read v.1 U) = some t
  cases e : pickPair (good.image fun W => (W,U)) with
  | none => exact (pickPair_none.mp e ⟨_,mem_image.mpr ⟨_,hit,rfl⟩⟩).elim
  | some v => exact ⟨_,rfl⟩

theorem smallRoot_iff (sym : ∀ x y, G x y = G y x) :
    (∃ t, smallRoot G U A k = some t) ↔ ∃ W ∈ allRoots G U k, A ⊆ W := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨l,all,c,w,a⟩ := smallRoot_some sym h
    exact ⟨_,(mem_allRoots sym).mpr ((full_branch sym).mpr ⟨_,l,all,c,w,rfl⟩),a⟩
  rintro ⟨W,h,a⟩
  obtain ⟨t,l,all,c,w,rfl⟩ := (full_branch sym).mp ((mem_allRoots sym).mp h)
  exact smallRoot_exists sym l all c w a

end HasseJump.Frontier.Detour.Leaf.Direction
