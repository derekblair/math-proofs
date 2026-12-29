import MathProofs.DyadicRank.MomentRediscoverPlan
import MathProofs.DyadicRank.MomentTransferRows

/-! The two filtered dictionaries need not agree, even when the
original support is symmetric. Reverse the endpoint masks to bound
the incoming dictionary by the same original rows. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentPrune (Masks prune keep_iff mem_prune)
open MomentTransfer (row_mem)
open MomentTwin (Undirected canonical canonical_valid canonical_left canonical_right)
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ} {N G : Input n} {A : Finset (Finset (Fin n))}

def reverseMasks (s : Masks n) : Masks n := ⟨s.dst,s.mid,s.src⟩

theorem columns (h : Undirected N) (s : Masks n) (x : Fin n) :
    sources (prune s N) x = (prune (reverseMasks s) N x).toFinset := by
  ext y
  simp only [sources,mem_filter,mem_univ,true_and,List.mem_toFinset,mem_prune,keep_iff,
    reverseMasks,h y x]
  exact and_congr_right fun _ =>
    ⟨fun u => u.elim (fun v => Or.inr ⟨v.2,v.1⟩) (fun v => Or.inl ⟨v.2,v.1⟩),
     fun u => u.elim (fun v => Or.inr ⟨v.2,v.1⟩) (fun v => Or.inl ⟨v.2,v.1⟩)⟩

theorem left_count (h : ∀ x, (G x).toFinset ∈ A) :
    (univ.image (canonical G).left).card ≤ A.card := by
  refine card_le_card_of_injOn (fun x => (G x).toFinset) (fun x _ => h x) ?_
  intro u hu v hv he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  exact (canonical_left G x y).mpr (((canonical_valid G).1 x).trans
    (he.trans ((canonical_valid G).1 y).symm))

theorem right_count (h : ∀ x, sources G x ∈ A) :
    (univ.image (canonical G).right).card ≤ A.card := by
  refine card_le_card_of_injOn (sources G) (fun x _ => h x) ?_
  intro u hu v hv he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  exact (canonical_right G x y).mpr (((canonical_valid G).2 x).trans
    (he.trans ((canonical_valid G).2 y).symm))

/-- Each complete surviving row is visible in some original trace.
An isolated vertex needs no witness if the blank is in the pool. -/
def Visible (N G : Input n) (A : Finset (Finset (Fin n))) :=
  ∀ x, (G x).toFinset = ∅ ∨
    ∃ t, (G x).toFinset ⊆ t ∧ (N x).toFinset ∩ t ∈ A

theorem visible_mem {s : Masks n} (h : Visible N (prune s N) A) (x : Fin n) :
    (prune s N x).toFinset ∈ MomentTransfer.expand s A := by
  rcases h x with he|⟨t,ht,hu⟩
  · rw [he]
    exact mem_insert_self _ _
  have hv := row_mem s N x t hu
  rw [inter_eq_left.mpr ht] at hv
  exact hv

end DyadicRank.MomentRediscover
