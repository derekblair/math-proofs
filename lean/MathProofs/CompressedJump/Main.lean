import Mathlib.Data.Nat.Find
import MathProofs.CompressedJump.Produce
import MathProofs.CompressedJump.CheckTrace
import MathProofs.CompressedJump.Compression
import MathProofs.CompressedJump.Expansion
import MathProofs.CompressedJump.Certified
import MathProofs.CompressedJump.TwoChains

/-! # Unconditional support and succinct witnesses, including both endpoints -/
namespace CompressedJump
variable {α : Type*}

/-- Empty bases have no effect. Removing them makes every exponent fit
in the same bit budget as the expanded length. -/
def trim (c : Code α) : Code α := c.filter (fun f => !f.1.isEmpty)

theorem decode_trim (c : Code α) : decode (trim c) = decode c := by
  induction c with
  | nil => rfl
  | cons f c ih =>
    obtain ⟨w,k⟩ := f
    cases w with
    | nil =>
      have e : copies ([] : List α) k = [] := List.eq_nil_of_length_eq_zero (by simp)
      simp [trim] at ih ⊢
      rw [ih,e]; rfl
    | cons => simp [trim] at ih ⊢; rw [ih]

theorem exponent_bound {f : List α × Nat} {c : Code α} (hf : f ∈ trim c) :
    f.2 ≤ (decode c).length := by
  obtain ⟨hm,hne⟩ := List.mem_filter.mp hf
  have pos : 1 ≤ f.1.length := by
    cases he : f.1 with
    | nil => simp [he] at hne
    | cons => simp
  obtain ⟨p,s,e⟩ := List.append_of_mem hm
  subst c
  obtain ⟨w,k⟩ := f
  have lower := Nat.mul_le_mul_left k pos
  rw [Nat.mul_one] at lower
  change k ≤ k * w.length at lower
  simp only [decode_append,decode_cons,List.length_append,copies_length]
  omega

variable [PartialOrder α]

theorem insert_legal (x : α) {w : List α} (h : Legal w) :
    ∃ v, v.Perm (x :: w) ∧ Legal v := by
  classical
  induction w with
  | nil => exact ⟨[x],.rfl,by simp⟩
  | cons a w ih =>
    by_cases xa : x < a
    · refine ⟨x :: a :: w,.rfl,legal_cons.mpr ⟨?_,h⟩⟩
      intro y hy lt
      exact (Priority.available_head h).2 y hy (lt.trans xa)
    obtain ⟨v,ev,hv⟩ := ih (legal_cons.mp h).2
    refine ⟨a :: v,(ev.cons a).trans (.swap _ _ _),legal_cons.mpr ⟨?_,hv⟩⟩
    intro y hy
    rcases List.mem_cons.mp (ev.subset hy) with rfl | hy
    · exact xa
    · exact (legal_cons.mp h).1 _ hy

theorem legal_order (types : List α) : ∃ u, u.Perm types ∧ Legal u := by
  induction types with
  | nil => exact ⟨[],.rfl,legal_nil⟩
  | cons x types ih =>
    obtain ⟨w,e,h⟩ := ih
    obtain ⟨u,eu,hu⟩ := insert_legal x h
    exact ⟨u,eu.trans (e.cons x),hu⟩

variable [DecidableEq α] [DecidableLE α]

/-- A size-bounded code for the requested multiplicities and exact score. -/
def Witness (q N : Nat) (L : α → Nat) (t : Nat) (c : Code α) : Prop :=
  Narrow 2 c ∧ c.length ≤ (5*q+4)*q ∧ (∀ f ∈ c, f.2 ≤ N) ∧
    Fits L (decode c) ∧ scan none c = t

theorem bounded_witness {L : α → Nat} {w : List α} (hw : Fits L w)
    (q N : Nat) (size : w.dedup.length ≤ q) (len : w.length = N) :
    ∃ c : Code α, Witness q N L (jumps w) c := by
  obtain ⟨c,hc,lc,legal,e,s⟩ := compress w hw.1 _ size
  refine ⟨trim c, fun f hf => hc f (List.mem_filter.mp hf).1,
    List.length_filter_le _ _ |>.trans (lc.trans (Nat.mul_le_mul_left _ size)),
    fun _ hf => (exponent_bound hf).trans (e.length_eq.trans len).le, ?_⟩
  rw [scan_eq,decode_trim]
  exact ⟨⟨legal,fun a => (e.count_eq a).trans (hw.2 a)⟩,s.cost none⟩

/-- Exact interval, quotient minimum, compact maximizing order and compact
witness for every intermediate score. No high witness, cut, rank or graph
formula is supplied by the caller. -/
theorem spectrum (types : List α) (nd : types.Nodup) (all : ∀ a, a ∈ types)
    (L : α → Nat) (pos : ∀ a, 0 < L a) :
    ∃ (u : List α) (d : Code α), u.Perm types ∧ Legal u ∧
      Witness types.length (inflate L types).length L (scan none d) d ∧
      ∀ t, ((∃ w, Fits L w ∧ jumps w = t) ↔ jumps u ≤ t ∧ t ≤ scan none d) ∧
        (jumps u ≤ t → t ≤ scan none d →
          ∃ c : Code α, Witness types.length (inflate L types).length L t c) := by
  classical
  obtain ⟨v,ev,hv⟩ := legal_order types
  let P := fun t => ∃ u : List α, u.Perm types ∧ Legal u ∧ jumps u = t
  have ex : ∃ t, P t := ⟨_,v,ev,hv,rfl⟩
  obtain ⟨u,eu,hu,ju⟩ := Nat.find_spec ex
  have counts (a : α) : (inflate L types).count a = L a := by
    rw [inflate_count,nd.count_of_mem (all a),Nat.one_mul]
  have low : Fits L (inflate L u) := by
    refine ⟨inflate_legal L hu,fun a => ?_⟩
    rw [inflate_count,eu.count_eq,nd.count_of_mem (all a),Nat.one_mul]
  have lowScore : jumps (inflate L u) = jumps u := inflate_score L u (fun a _ => pos a) none
  have least (w : List α) (hw : Fits L w) : jumps u ≤ jumps w := by
    obtain ⟨z,hz,nz,az,lz⟩ := (minimum_iff L pos (jumps w)).mp ⟨w,hw,le_rfl⟩
    have ez := (List.perm_ext_iff_of_nodup nz nd).mpr (fun a => iff_of_true (az a) (all a))
    rw [ju]
    exact (Nat.find_min' ex (show P (jumps z) from ⟨z,ez,hz,rfl⟩)).trans lz
  have pack (w : List α) (hw : Fits L w) :
      ∃ c : Code α, Witness types.length (inflate L types).length L (jumps w) c := by
    have e : w.Perm (inflate L types) :=
      List.perm_iff_count.mpr fun a => (hw.2 a).trans (counts a).symm
    exact bounded_witness hw _ _ ((List.nodup_dedup _).length_le_of_subset
      (fun a _ => all a)) e.length_eq
  obtain ⟨_,z,_,_,_,_,hz,_,best⟩ := expanded_optimum _ low
  obtain ⟨d,hd⟩ := pack _ hz
  have sd := hd.2.2.2.2
  refine ⟨u,d,eu,hu,by rw [sd]; exact hd,fun t => ?_⟩
  rw [sd]
  have realize := fun lo hi => support_interval low hz t (lowScore.le.trans lo) hi
  refine ⟨⟨?_,fun h => realize h.1 h.2⟩,?_⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨least w hw,best w hw⟩
  · intro lo hi
    obtain ⟨w,hw,rfl⟩ := realize lo hi
    exact pack w hw

end CompressedJump

namespace CompressedJump
open Scheduler
attribute [local instance] Scheduler.labelLE
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]

/-- From the finite quotient and its multiplicities alone, generate a
maximizing GreedLex trace with a fixed type-index tie break. The literal
trace, sequential ranks and signatures occur only in the specification. -/
theorem greedy_generation (types : List α) (nd : types.Nodup) (all : ∀ a, a ∈ types)
    (L : α → Nat) (pos : ∀ a, 0 < L a) :
    let c := produce types L
    Small types.length (total types L) c ∧ Fits L (decode c) ∧
    (∃ r sig, Priority.Sequential r (number (decode c)) sig ∧
      ByIndex types r (decode c) ∧ Priority.Greedy r none (number (decode c))) ∧
    ∀ v, Fits L v → jumps v ≤ scan none c := by
  obtain ⟨u,e,ok⟩ := legal_order types
  have fit : Fits L (inflate L u) := by
    refine ⟨inflate_legal L ok,fun a => ?_⟩
    rw [inflate_count,e.count_eq,nd.count_of_mem (all a),Nat.one_mul]
  obtain ⟨w,r,sig,hw,s,idx,g⟩ := indexed_greedy types L all _ fit
  obtain ⟨eq,small⟩ := produce_eq types L nd all pos hw s idx g
  subst w
  exact ⟨small,hw,⟨r,sig,s,idx,g⟩,optimal L hw s g⟩

end CompressedJump
