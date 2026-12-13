import MathProofs.CompressedJump.Main
import MathProofs.CompressedJump.Stages

/-! # Direct quotient generation, with no guesses of block widths -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

variable [PartialOrder α] [DecidableLE α] {p : Option α} {types : List α}

open Priority
attribute [local instance] Scheduler.labelLT Scheduler.labelLE
variable [DecidableLT α] (types : List α) (L : α → Nat)

def prepare : Data α :=
  let h := heights types L
  let t := bits types L h
  ⟨h,fun a b => t (a,b),L,total types L⟩

def direct : Code α :=
  trim (stages (prepare types L) types types.length none (fun a => L a))

theorem direct_eq (nd : types.Nodup) (all : ∀ a, a ∈ types) (pos : ∀ a, 0 < L a)
    {w : List α} {ρ : Label α → Nat} {sig : Label α → List Nat}
    (fit : Fits L w) (seq : Sequential ρ (number w) sig) (idx : ByIndex types ρ w)
    (g : Greedy ρ none (number w)) :
    let c := direct types L
    decode c = w ∧ Small types.length (total types L) c := by
  obtain ⟨h,o⟩ := exists_offsets w fit.1
  have full (a) : a ∈ w := List.count_pos_iff.mp (by rw [fit.2];exact pos _)
  have ol : Offsets L h w := by
    have e : (fun a => w.count a) = L := funext fit.2
    rwa [e] at o
  have run := (run_iff seq o.depth _ (.refl _) fit.1 none (by simp)).mpr g
  have limit := (input_bounds types nd all L pos).2
  have sz := (List.nodup_dedup w).length_le_of_subset (fun a _ => all a)
  have len : w.length = total types L := by
    rw [total_eq]
    exact (List.perm_iff_count.mpr fun a => by
      rw [fit.2,inflate_count,nd.count_of_mem (all a),Nat.one_mul]).length_eq
  have start : (fun a => (L a : Int)) = inventory w := by funext;simp [inventory,fit.2]
  dsimp only [direct,prepare]
  rw [heights_eq types all L h full ol] at limit ⊢
  rw [bits_eq types all fit seq idx o,start]
  have ok := correct_reference fit seq limit
  have eq := stages_eq _ types ok nd all types.length none w sz
    (fun a => by simp [inventory,fit.2]) (masked_run fit.2 (.refl _) run)
  obtain ⟨width,count⟩ := stages_size (Data.mk h (fun a b => reference L h ρ (a,b)) L (total types L)) types types.length none (inventory w)
  refine ⟨(decode_trim _).trans eq,fun _ m => width _ (List.mem_filter.mp m).1,?_,?_⟩
  · apply (List.length_filter_le ..).trans (count.trans ?_)
    unfold budget ticks
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right;omega
  · intro b m;exact (exponent_bound m).trans (congrArg List.length eq |>.trans len).le

theorem maximizing (nd : types.Nodup) (all : ∀ a, a ∈ types) (pos : ∀ a, 0 < L a) :
    let c := direct types L
    Small types.length (total types L) c ∧ Fits L (decode c) ∧
    (∃ ρ sig, Sequential ρ (number (decode c)) sig ∧
      ByIndex types ρ (decode c) ∧ Greedy ρ none (number (decode c))) ∧
    ∀ v, Fits L v → jumps v ≤ scan none c := by
  obtain ⟨u,e,ok⟩ := legal_order types
  have fit : Fits L (inflate L u) := by
    refine ⟨inflate_legal L ok,fun a => ?_⟩
    rw [inflate_count,e.count_eq,nd.count_of_mem (all a),Nat.one_mul]
  obtain ⟨w,ρ,sig,hw,seq,idx,g⟩ := indexed_greedy types L all _ fit
  obtain ⟨eq,small⟩ := direct_eq types L nd all pos hw seq idx g
  subst w
  exact ⟨small,hw,⟨ρ,sig,seq,idx,g⟩,optimal L hw seq g⟩

end CompressedJump.Scheduler.Fast
