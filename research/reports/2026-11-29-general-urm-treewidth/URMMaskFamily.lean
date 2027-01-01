import URMMaskSplit
import URMProfileCensus

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth URMUnrank
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {a : Input V}

def fixedInput (w : Sym2 V → ℤ) (M : Finset (Sym2 V)) : Input V := ⟨M,M,w⟩

def maskedFamily (G : SimpleGraph V) (a : Input V) :=
  fiber (univ.filter (IsMatching G)) a.required a.allowed

theorem masked_mem {M : Finset (Sym2 V)} :
    M ∈ maskedFamily G a ↔ IsMatching G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed := by
  simp [maskedFamily,fiber]

theorem masked_split (G : SimpleGraph V) (a : Input V) (e : Sym2 V) :
    (maskedFamily G a).toList.Perm
      ((maskedFamily G (banEdge a e)).toList ++ (maskedFamily G (requireEdge a e)).toList) := by
  have apart : List.Disjoint (maskedFamily G (banEdge a e)).toList
      (maskedFamily G (requireEdge a e)).toList := by
    intro M l r
    have no := (masked_mem.mp (mem_toList.mp l)).2.2
    have yes := (masked_mem.mp (mem_toList.mp r)).2.1
    exact notMem_erase _ _ (no (yes (mem_insert_self _ _)))
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    (List.nodup_append'.mpr ⟨nodup_toList _,nodup_toList _,apart⟩)).mpr
  intro M
  simp only [List.mem_append,mem_toList,masked_mem,banEdge,requireEdge,insert_subset_iff]
  constructor
  · rintro ⟨matchM,req,allow⟩
    by_cases hit : e ∈ M
    · exact .inr ⟨matchM,⟨hit,req⟩,allow⟩
    · exact .inl ⟨matchM,req,fun i hi => mem_erase.mpr
        ⟨fun eq => hit (eq ▸ hi),allow hi⟩⟩
  · rintro (⟨m,r,d⟩|⟨m,⟨_,r⟩,d⟩)
    · exact ⟨m,r,d.trans (erase_subset _ _)⟩
    · exact ⟨m,r,d⟩

theorem bundle_selection (h : td.SubtreeValid G t) (f : V → Fin (t+1))
    (fit : InjectiveOnBag td.bag f) {R : Type} [CommRing R] (X : R) {p : Bundle (t+1)}
    (hp : p ∈ Bundle.expand (schedule a td f)) :
    ∃ M, Selection G a X td f (Bundle.read X p) M := by
  apply history_selection a X h f fit
  rw [← (Bundle.expansion X _).2]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

theorem family_of_bundle (h : td.RootValid G t)
    (req : a.required ⊆ td.introEdges) {p : Bundle (t+1)}
    (hp : p ∈ Bundle.expand (instructions a t td)) :
    (maskedFamily G a).Nonempty := by
  obtain ⟨M,s⟩ := bundle_selection h.1 _ (root_fits h) (0 : ℤ) hp
  exact ⟨M,masked_mem.mpr ⟨s.matched,fun i hi => s.required i (req hi) hi,s.allowed⟩⟩

/-- Once no introduced edge is undecided, either no history survives
or all surviving decisions are those of the only possible matching.
Extra allowed nonedges never occur in the program. -/
theorem forced_family (h : td.RootValid G t) (req : a.required ⊆ td.introEdges)
    (done : ∀ e ∈ td.introEdges, e ∈ a.allowed → e ∈ a.required) :
    (Bundle.expand (instructions a t td)).Perm
      ((maskedFamily G a).toList.flatMap fun M =>
        Bundle.expand (instructions (fixedInput a.weight M) t td)) := by
  by_cases ex : (maskedFamily G a).Nonempty
  · obtain ⟨M,hm⟩ := ex
    have uniq (N) (hn : N ∈ maskedFamily G a) : N = a.required := by
      obtain ⟨matchN,lo,hi⟩ := masked_mem.mp hn
      refine Subset.antisymm (fun e he => done e ?_ (hi he)) lo
      change e ∈ (↑td.introEdges : Set (Sym2 V))
      rw [h.2.2]
      exact matchN.1 e he
    have one : (maskedFamily G a).toList = [M] := by
      have eq : maskedFamily G a = {M} := by
        ext N
        rw [mem_singleton]
        exact ⟨fun hn => (uniq N hn).trans (uniq M hm).symm,by rintro rfl; exact hm⟩
      simp [eq]
    have same : instructions a t td = instructions (fixedInput a.weight M) t td := by
      refine schedule_masks a (fixedInput a.weight M) td (fun _ => (0 : Fin (t+1))) rfl ?_
      intro e he
      exact ⟨by simp [fixedInput,uniq M hm],
        fun hi => (masked_mem.mp hm).2.1 (done e he hi),fun hi => (masked_mem.mp hm).2.2 hi⟩
    rw [one,same,List.flatMap_cons,List.flatMap_nil,List.append_nil] <;> exact List.Perm.refl _
  · have none : Bundle.expand (instructions a t td) = [] := by
      cases eq : Bundle.expand (instructions a t td) with
      | nil => rfl
      | cons p ps =>
        have hp : p ∈ Bundle.expand (instructions a t td) := by simp [eq]
        exact (ex (family_of_bundle h req hp)).elim
    simp [none,not_nonempty_iff_eq_empty.mp ex]

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.masked_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.masked_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.bundle_selection
#print axioms URMForestLift.Reduction.Summary.Bits.Program.family_of_bundle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_family
