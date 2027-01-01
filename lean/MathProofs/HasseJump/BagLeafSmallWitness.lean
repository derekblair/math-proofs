import MathProofs.HasseJump.BagLeafReadScan

/-! # Recovering any partial or complete target row with small bags

An arbitrary root predicate permits a prescribed bag, a required
interface, or unrestricted choice. Test the desired union before
asking the scan for the one receipt to unfold.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B D F : Area n}
  {s : Target n} {H : Reader n} {p : Receipt n} {accept : Area n → Bool}

def approved (H : Reader n) (A F : Area n) (accept : Area n → Bool) (L : Rows n) :=
  L.filter fun v => accept v.1 = true ∧ extendible H.test A v.1 v.2 F = true

def request (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Reader n) (s : Target n)
    (F : Area n) (accept : Area n → Bool) : Option (Receipt n) :=
  let T := readScan G U A k H s
  (pickPair (approved H A F accept T.keys)).map fun v => restore H v (T.read v) F

theorem request_some (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H)
    (h : request G U A k H s F accept = some p) :
    ∃ W, accept W = true ∧ Sized G U A k s (allowance U A k s) (U.card+1) (W,F) p := by
  obtain ⟨⟨W,V⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m,yes,pass⟩ := mem_filter.mp (pickPair_some e)
  have spec := readScan_spec (A := A) sym ok s
  rw [spec.1] at m
  exact ⟨W,yes,restore_spec sym ok (spec.2 _ m).2 pass⟩

theorem request_iff (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H) :
    (∃ p, request G U A k H s F accept = some p) ↔
      ∃ W, accept W = true ∧ (W,F) ∈ targetRows G U A k s := by
  let T := readScan G U A k H s
  have keys : T.keys = messages G U A k s :=
    (readScan_spec sym ok s).1.trans (scan_eq sym ok.1 s)
  have eq : (approved H A F accept T.keys).Nonempty ↔
      ∃ W, accept W = true ∧ (W,F) ∈ targetRows G U A k s := by
    rw [keys]
    constructor
    · rintro ⟨⟨W,V⟩,h⟩
      obtain ⟨m,a,b⟩ := mem_filter.mp h
      exact ⟨W,a,(target_messages sym).mpr ⟨V,m,(extendible_iff ok.1).mp b⟩⟩
    rintro ⟨W,a,m⟩
    obtain ⟨V,h,b⟩ := (target_messages sym).mp m
    exact ⟨(W,V),mem_filter.mpr ⟨h,a,(extendible_iff ok.1).mpr b⟩⟩
  rw [← eq]
  change (∃ p, (pickPair (approved H A F accept T.keys)).map
    (fun v => restore H v (T.read v) F) = some p) ↔ _
  cases e : pickPair (approved H A F accept T.keys) with
  | none => simp [pickPair_none.mp e]
  | some v => exact ⟨fun _ => ⟨_,pickPair_some e⟩,fun _ => ⟨_,rfl⟩⟩

def smallAt (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) (B F : Area n) :=
  request G U A k (reader G U k) s F fun W => decide (W = B)

theorem smallAt_iff (sym : ∀ x y, G x y = G y x) :
    (∃ p, smallAt G U A k s B F = some p) ↔ (B,F) ∈ targetRows G U A k s := by
  simp only [smallAt,request_iff sym (reader_sound sym),decide_eq_true_eq,exists_eq_left]

theorem smallAt_some (sym : ∀ x y, G x y = G y x) (h : smallAt G U A k s B F = some p) :
    Sized G U A k s (allowance U A k s) (U.card+1) (B,F) p := by
  obtain ⟨W,a,hp⟩ := request_some sym (reader_sound sym) h
  exact of_decide_eq_true a ▸ hp

theorem smallAt_complete (sym : ∀ x y, G x y = G y x) :
    (∃ p, smallAt G U A k s B U = some p) ↔ B ∈ directional G U A k s := by
  rw [smallAt_iff sym,directional_eq sym]
  constructor
  · exact fun m => mem_image.mpr ⟨(B,U),mem_filter.mpr ⟨m,rfl⟩,rfl⟩
  intro m
  obtain ⟨⟨X,Y⟩,h,e⟩ := mem_image.mp m
  obtain ⟨hit,all⟩ := mem_filter.mp h
  exact (show (X,Y) = (B,U) from Prod.ext e all) ▸ hit

theorem smallAt_result (sym : ∀ x y, G x y = G y x) (h : smallAt G U A k s B U = some p) :
    Realization G U A k s p ∧ p.tree.bag = B :=
  (smallAt_some sym h).good.finish sym

def smallWitness (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  request G U A k (reader G U k) s U fun _ => true

theorem smallWitness_iff (sym : ∀ x y, G x y = G y x) :
    (∃ p, smallWitness G U A k s = some p) ↔ (directional G U A k s).Nonempty := by
  simp only [smallWitness,request_iff sym (reader_sound sym),true_and,Finset.Nonempty,
    ← smallAt_complete sym,smallAt_iff sym]

theorem smallWitness_some (sym : ∀ x y, G x y = G y x)
    (h : smallWitness G U A k s = some p) :
    Realization G U A k s p ∧
      forks p.tree ≤ allowance U A k s * (2 * U.card + 3) + (U.card+1) := by
  obtain ⟨W,_,a⟩ := request_some sym (reader_sound sym) h
  exact ⟨(a.good.finish sym).1,a.cost.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ a.retained) _)⟩

end HasseJump.Frontier.Detour.Leaf.Direction
