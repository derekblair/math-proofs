import URMValidate
import URMHistogram

namespace URMPortEncoding.Machine

/-- One Boolean result per entry, with a rejecting sentinel. -/
def trials {α : Type} (f : α → Bool) : List α → Plan Bool
  | [] => .atom false
  | a :: l => .choice (.atom (f a)) (trials f l)

theorem trials_count {α : Type} (f : α → Bool) (l : List α) :
    (trials f l).hist true = (l.filter f).length := by
  induction l with
  | nil => simp [trials,Plan.hist]
  | cons a l ih => cases h : f a <;> simp [trials,Plan.hist,h,ih,Nat.add_comm]

variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype L]
variable (G : V → V → Prop) [DecidableRel G] (t : Term V L)

abbrev Tape := Finset V × List.Vector (Finset (L × L)) (stream id t).length

def writeTape (m : Choice V) : Tape t :=
  (m.1,⟨stream (extend m.1 m.2) t,stream_length _ _ _⟩)

def readTape (z : Tape t) : Choice V := ⟨z.1,readMate z.1 t z.2.val⟩

def passes (keep : Choice V → Bool) (z : Tape t) :=
  validate z.1 G t z.2.val && keep (readTape t z)

variable (ok : t.Valid) (all : t.support = Set.univ) (graph : G = t.edge)
    (sym : ∀ ⦃x y⦄, G x y → G y x)
include ok all graph sym

theorem tape_count (keep : Choice V → Bool) :
    (trials (passes G t keep) (Finset.univ : Finset (Tape t)).toList).hist true =
      Nat.card {m : Choice V // URM G m ∧ keep m = true} := by
  let l := (Finset.univ : Finset (Tape t)).toList
  have sub (A : Finset V) : ↑A ⊆ t.support := by rw [all]; exact Set.subset_univ _
  have forward (z : Tape t) (hz : z ∈ (l.filter (passes G t keep)).toFinset) :
      (readTape t z ∈ census G t ∧ keep (readTape t z) = true) ∧
      writeTape t (readTape t z) = z := by
    obtain ⟨v,k⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
    obtain ⟨h,e⟩ := (validate_spec z.1 G t ok (sub _) graph sym z.2.val _).mp ⟨v,rfl⟩
    exact ⟨⟨(census_spec G t ok all graph sym _).mpr h,k⟩,Prod.ext rfl (Subtype.ext e)⟩
  have backward (m : Choice V) (hm : m ∈ (census G t).filter fun m => keep m = true) :
      writeTape t m ∈ (l.filter (passes G t keep)).toFinset ∧ readTape t (writeTape t m) = m := by
    obtain ⟨a,k⟩ := Finset.mem_filter.mp hm
    have h := (census_spec G t ok all graph sym m).mp a
    obtain ⟨v,e⟩ := (validate_spec m.1 G t ok (sub _) graph sym _ m.2).mpr ⟨h,rfl⟩
    have r : readTape t (writeTape t m) = m := congrArg (Sigma.mk m.1) e
    refine ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [l],?_⟩),r⟩
    unfold passes
    rw [r]
    exact Bool.and_eq_true _ _ |>.mpr ⟨v,k⟩
  rw [trials_count,← census_count G t ok all graph sym keep,
    ← List.toFinset_card_of_nodup (show (l.filter (passes G t keep)).Nodup from
      (Finset.nodup_toList _).filter _)]
  exact Finset.card_bij' (fun z _ => readTape t z) (fun m _ => writeTape t m)
    (fun z h => Finset.mem_filter.mpr (forward z h).1) (fun m h => (backward m h).1)
    (fun z h => (forward z h).2) (fun m h => (backward m h).2)

end URMPortEncoding.Machine
