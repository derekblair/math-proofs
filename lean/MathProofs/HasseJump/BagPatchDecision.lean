import MathProofs.HasseJump.BagDetourExact
import MathProofs.HasseJump.BagPatchRank

/-! # From prefix counts or short restorations to both optima

The code can change its proposal source at every budget. For recovery
only the proposals at the optimum need to cover all small separators.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Patch
open Transfer.Traversal (seek seek_spec Solution)

variable {P : Poset} {k e r d q : ℕ}

def panel (P : Poset) (vs : List (Fin P.code.N)) (k : ℕ) (F : Source P.code.N) :
    Directory :=
  ((Detour.Patch.bank (graph P) k F vs).image (Slices.names P)).sort (· ≤ ·)

variable {vs : List (Fin P.code.N)} {F : Source P.code.N}

theorem panel_length (budget : Along (fun U => (F U).card ≤ q) vs) :
    (panel P vs k F).length ≤ (1 + vs.length * (q + q*q)) * 2^(k+1) + 1 := by
  rw [panel,Finset.length_sort]
  exact card_image_le.trans (bank_card budget)

theorem panel_covers (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Enough (graph P) k F) vs) {T : Decomposition (HasseAdj P.code.rel) k}
    (rowsT : Supported T) : Covers T (panel P vs k F) := by
  have add (X) (m : X ∈ Detour.Patch.bank (graph P) k F vs) : Slices.names P X ∈ panel P vs k F := by
    rw [panel,Finset.mem_sort]
    exact mem_image.mpr ⟨X,m,rfl⟩
  refine ⟨add ∅ (mem_insert_self _ _),?_⟩
  intro i X sub
  obtain ⟨B,c,sz,inc⟩ := rowsT i
  exact add X (bank_mem (graph_sym P) ok nd all c sz (sub.trans inc))

theorem panel_iff (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Enough (graph P) k F) vs) :
    accepts P (panel P vs k F) k = true ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  refine ⟨fun m => sound m,fun le => ?_⟩
  obtain ⟨_,rowsT⟩ := supported le
  exact complete (panel_covers nd all ok rowsT)

theorem patch_iff (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Packing (graph P) k r d) vs) :
    accepts P (panel P vs k (proposals (graph P) k r d)) k = true ↔
      treewidth (HasseAdj P.code.rel) ≤ k :=
  panel_iff nd all (Detour.Patch.enough (graph_sym P) ok)

def scan (P : Poset) (vs : List (Fin P.code.N)) (offer : ℕ → Source P.code.N) :=
  seek (fun i => accepts P (panel P vs i (offer i)) i) P.code.N 0

def recover (P : Poset) (vs : List (Fin P.code.N)) (offer : ℕ → Source P.code.N) :
    Solution :=
  let w := scan P vs offer
  report P (panel P vs w (offer w)) w

variable {offer : ℕ → Source P.code.N}

theorem scan_eq (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Enough (graph P) k (offer k)) vs)
    (best : k = treewidth (HasseAdj P.code.rel)) :
    scan P vs offer = k := by
  have hi : k ≤ 0 + P.code.N := by rw [best,zero_add]; exact Atoms.width_size P
  have yes := (panel_iff nd all ok).mpr best.ge
  obtain ⟨le,pass⟩ := seek_spec (fun i => accepts P (panel P vs i (offer i)) i)
    P.code.N 0 k (Nat.zero_le _) hi yes
  exact le_antisymm le (best.le.trans (sound pass))

theorem recover_checked (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Enough (graph P) k (offer k)) vs)
    (best : k = treewidth (HasseAdj P.code.rel))
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,recover P vs offer) = ((true,true),true) ∧
      (recover P vs offer).2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨_,rowsT⟩ := supported best.ge
  simp only [recover,scan_eq (offer := offer) nd all ok best]
  exact checked (panel_covers nd all ok rowsT) best valid

def fromNets (P : Poset) (vs : List (Fin P.code.N)) (r d : ℕ) :=
  recover P vs (fun i => proposals (graph P) i r d)

theorem rank_joint (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (RankBound (graph P) (treewidth (HasseAdj P.code.rel)) e d) vs)
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,fromNets P vs (e+1) d) = ((true,true),true) ∧
      (fromNets P vs (e+1) d).2.2.2.length = 2*P.code.N+1 :=
  recover_checked (offer := fun i => proposals (graph P) i (e+1) d) nd all
    (Detour.Patch.enough (graph_sym P) (ok.imp fun _ h => h.packing)) rfl valid

theorem fallback_joint (P : Poset) :
    let w := fromNets P (List.finRange P.code.N) P.code.N 0
    Incidence.Coded.Review.check Incidence.Coded.Review.exhaustive (P,w) = ((true,true),true) ∧
      w.2.2.2.length = 2*P.code.N+1 :=
  recover_checked (P := P) (offer := fun i => proposals (graph P) i P.code.N 0)
    (List.nodup_finRange _) (by ext; simp)
    (Detour.Patch.enough (graph_sym P) (fallback _ (treewidth (HasseAdj P.code.rel)) _ _)) rfl
    Incidence.Coded.Review.exhaustive_ok

end HasseJump.Frontier.Exact.Corridor
