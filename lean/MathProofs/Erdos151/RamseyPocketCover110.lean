import MathProofs.Erdos151.RamseyBlank110
import MathProofs.Erdos151.RamseyContact110

/-! One cover suffices for two different deletions. At cap seven,
a single new vertex already requires a zero signature. At cap eight
the seven neighbors of a root require a pack. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.PocketCover110
open ActiveCuts ActiveCuts.RowMasks Contact109

variable {V : Type} {G : SimpleGraph V} {S M P : Finset V} {z : V}

/-- A new vertex whose neighbors are independent must meet every
independent seven. The nonzero part of the spoke test rules this out. -/
theorem no_blank [Fintype V] {g : List ℕ} {f : ℕ → V} {d : ℕ}
    (h : Thin G S 7) (i : z ∈ S) (r : Layout G (S.erase z) g f)
    (ok : spokeCheck 7 d g = true) : False := by
  have sub : neighborsIn G S z ⊆ S.erase z := by
    intro x j
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    exact mem_erase.mpr ⟨e.ne.symm,m⟩
  obtain ⟨J,bigger,mx⟩ : ∃ J, neighborsIn G S z ⊆ J ∧ MaxRow G (S.erase z) J :=
    exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ S.erase z ∧ Independent G I) _
      ⟨sub,neighbors_independent h.tf i⟩
  obtain ⟨a,j,code⟩ := r.complete mx
  have present : signatureAt 7 a.1 (rows g) ∈ spokeSignatures 7 g :=
    List.mem_map.mpr ⟨a,j,rfl⟩
  change ((spokeSignatures 7 g).all (fun x => x != 0) &&
    excludes d (spokeSignatures 7 g)) = true at ok
  have nz : signatureAt 7 a.1 (rows g) ≠ 0 := by
    simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ present
  obtain ⟨l,bit⟩ := Nat.exists_testBit_of_ne_zero nz
  obtain ⟨t,u,size,miss,_⟩ := common_bit_at bit bit
  obtain ⟨T,s,ind,card,c⟩ := r.sound u
  have apart := r.disjoint s c code miss
  have free : Independent G (insert z T) := by
    apply ind.insert_of
    intro x m e
    exact disjoint_left.mp apart m (bigger (mem_neighbors.mpr ⟨(mem_erase.mp (s m)).2,e⟩))
  have bound := h.cap _ (insert_subset i (s.trans (erase_subset _ _))) free
  have no : z ∉ T := fun m => (mem_erase.mp (s m)).1 rfl
  rw [card_insert_of_notMem no,card,size] at bound
  omega

def Through80 : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S M P : Finset V},
    Cut G S M P → mass G S ≤ 160 →
      ∃ g f, Layout G S g f ∧ spokeCheck 7 7 g = true

theorem blank [Fintype V] (cover : Through80) (h : Blank110.Data G S M z)
    (hit : ∃ y ∈ Windows109.group G S M 1, G.Adj y z ∧
      2 ≤ (neighborsIn G (Windows109.group G S M 1) y).card)
    (cut : Cut G (S.erase z) M P) : False := by
  obtain ⟨g,f,r,ok⟩ := cover cut (h.erase hit)
  exact no_blank h.thin (mem_sdiff.mp h.member).1 r ok

private theorem transport {d e : DecidableEq V} (cut : @Cut V d G S M P) :
    @Cut V e G S M P := by
  cases Subsingleton.elim d e
  exact cut

theorem contact (cover : Through80) (m : ℕ) : PocketContactTest m := by
  intro G B z p _ _ _ _ _ window
  have bound : mass G (dual G univ z) ≤ 160 := by
    rcases window with lo|⟨eq,_⟩ <;> omega
  obtain ⟨g,f,r,ok⟩ := cover (transport (of_pair p)) bound
  exact (not_lt_of_ge p.cut.1.ge) (r.spoke_bound p.thin (mem_univ z) ok)

end Erdos151.PocketCover110
