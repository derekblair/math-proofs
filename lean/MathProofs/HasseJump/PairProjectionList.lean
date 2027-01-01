import MathProofs.HasseJump.PairProjectionGeometry
import MathProofs.HasseJump.PairProjectionTest
import MathProofs.HasseJump.CountDistinct

/-! # The deletion list on the smaller order

Floor division sends either copy to its owner. Keep the last occurrence
of each owner so that the resulting list again charges each vertex once.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param Finset CountProgram

def owners (l : List ℕ) := (l.map (· / 2)).dedup

theorem owners_length (l : List ℕ) : (owners l).length ≤ l.length :=
  (List.dedup_sublist (l.map (· / 2))).length_le.trans_eq (List.length_map _)

theorem pts_owners {M : CostModel} : PTS M owners := by
  let same := fun x y : ℕ => decide (x = y)
  have scan : PTS M fun xs : List ℕ => xs.dedup := by
    refine (Distinct.pts_keep same (PTS.eq' PTS.fst PTS.snd)).of_eq fun xs => ?_
    have h := Distinct.decode same id (fun x y => by simp [same]) xs
    simpa only [List.map_id] using h.symm
  have halve : PTS M fun i : ℕ => i / 2 := PTS.ident.div (PTS.const 2)
  exact (PTS.map' halve).comp scan

theorem owners_valid {n : ℕ} {l : List ℕ} (hn : 2 * (n / 2) = n)
    (valid : Modulator.ValidList n l) : Modulator.ValidList (n/2) (owners l) := by
  have small (i) (m : i ∈ owners l) : i < n/2 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp m)
    have := valid.1 x hx
    omega
  refine ⟨small,?_⟩
  rw [← List.toFinset_card_of_nodup (show (owners l).Nodup from List.nodup_dedup _)]
  symm
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · exact fun _ h => List.mem_toFinset.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    have m := List.mem_toFinset.mp hi
    exact ⟨⟨i,small i m⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

variable {P : Poset} {l : List ℕ}

theorem copy_edges (h : P.code.height ≤ 2) {hn : EvenSize P.code} (pr : Private hn)
    (a b : Node (Half P.code)) (adj : PairGraph.lifted (code P.code).rel a b) :
    HasseAdj P.code.rel (label hn a) (label hn b) := by
  have one (x y : Node (Half P.code)) (e : LiftRel (Covers (code P.code).rel) x y) :
      Covers P.code.rel (label hn x) (label hn y) := by
    have comp := (relabel h pr x y).mp
      ⟨e.1,e.2.1,e.2.2.imp_right (cover_arc P.code)⟩
    exact ⟨comp,fun _ a b => shallow h a b⟩
  exact adj.imp (fun e => one a b e.1) (fun e => one b a e.1)

theorem deletion (h : P.code.height ≤ 2) (pairs : KnownPairs P.code)
    (forest : ForestAfter (HasseAdj P.code.rel) (deletionSet P.code.N l))
    (four : FourAfter (HasseAdj P.code.rel) (deletionSet P.code.N l)) :
    ∃ D : StarDeletion (HasseAdj (code P.code).rel) (deletionSet (P.code.N/2) (owners l)),
      ∃ side, D.Uniform side := by
  classical
  obtain ⟨hn,pr,strict⟩ := (recognize h).mp pairs
  letI : IsStrictOrder (Half P.code) (code P.code).rel := strict
  let e := label hn
  let G := fun x y => HasseAdj P.code.rel (e x) (e y)
  let B := univ.filter fun x => e x ∈ deletionSet P.code.N l
  have mem (x) : x ∈ B ↔ e x ∈ deletionSet P.code.N l :=
    ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have same (x y) : G x y ↔ HasseAdj P.code.rel (e x) (e y) := Iff.rfl
  refine project_stars (G := G) (fun _ _ edge => Or.symm edge) (copy_edges h pr) ?_
    (ForestAfter.pull e mem same forest) (FourAfter.pull e mem same four)
  intro x hx b m
  apply hx
  refine mem_filter.mpr ⟨mem_univ _,List.mem_dedup.mpr (List.mem_map.mpr ?_)⟩
  refine ⟨(e (x,b)).val,(mem_filter.mp ((mem _).mp m)).2,?_⟩
  change (2*x.val+b.toNat) / 2 = x.val
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

end HasseJump.PairProjection
