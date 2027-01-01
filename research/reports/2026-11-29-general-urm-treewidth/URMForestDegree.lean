import URMForestReplay
import URMForestGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Test against both current ports. A masked occurrence contributes
nothing, even if one or both of its ports still match. -/
def touches (z : Frame v m d) (x : Bus d) (i : Fin m) : Output Bool :=
  let l := equalWord (z.ends (i,false)) x
  let r := equalWord (z.ends (i,true)) x
  ⟨z.edges i && (l.value || r.value),l.gates+r.gates+2⟩

def touchPrice (d : ℕ) := 2*(2*d+1)+2

theorem touches_gates (z : Frame v m d) (x : Bus d) (i : Fin m) :
    (touches z x i).gates = touchPrice d := by
  simp only [touches,equalWord_gates,touchPrice,two_mul]

theorem touches_iff (hv : v < 2^d) (t : SmallTree v m) (x : Fin v) (i : Fin m) :
    (touches (frameOf d t) (digits d x.val) i).value = true ↔ i ∈ incident t x := by
  change (decide (i ∈ t.edges) &&
    ((equalWord (digits d (t.ends i).1.val) (digits d x.val)).value ||
     (equalWord (digits d (t.ends i).2.val) (digits d x.val)).value)) = true ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,equalName hv,
    incident,mem_filter]

/-- Counting below the sentinel m counts every enabled incidence.
Clipping the comparison constant to m works even at width zero. -/
def lowDegree (d : ℕ) (a : Bus m) : Output Bool :=
  let count := belowWord a (digits d m)
  let cmp := wins d (digits (d+1) (min 2 m)) count.value
  ⟨cmp.value,count.gates+cmp.gates⟩

theorem lowDegree_gates (d : ℕ) (a : Bus m) :
    (lowDegree d a).gates = belowPrice m d + 6*(d+1) := by
  simp only [lowDegree,belowWord_gates,wins_gates]

theorem lowDegree_iff (hm : m < 2^d) (s : Finset (Fin m)) :
    (lowDegree d (maskBits s)).value = true ↔ s.card ≤ 2 := by
  have card := mask_size s
  have top (a b : ℤ) : a = max a b ↔ b ≤ a :=
    ⟨fun h => (le_max_right a b).trans h.ge,fun h => (max_eq_left h).symm⟩
  simp only [lowDegree,belowWord_size s hm,wins_spec,decide_eq_true_eq,top,score,
    number_digits _ _ ((min_le_right 2 m).trans_lt (wider_fit hm)),
    number_digits _ _ (card.trans_lt (wider_fit hm))]
  omega

def eligible (z : Frame v m d) (a : Bus v) (x : Fin v) : Output Bool :=
  let h := touches z (digits d x.val)
  let ok := lowDegree d (fun i => (h i).value)
  ⟨(z.vertices x && Bool.xor (a x) true) && ok.value,
    (∑ i, (h i).gates)+ok.gates+3⟩

def eligiblePrice (m d : ℕ) := m*touchPrice d + (belowPrice m d + 6*(d+1)) + 3

theorem eligible_gates (z : Frame v m d) (a : Bus v) (x : Fin v) :
    (eligible z a x).gates = eligiblePrice m d := by
  simp only [eligible,touches_gates,lowDegree_gates,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id,Fintype.card_fin,eligiblePrice]

theorem eligible_iff (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (x : Fin v) :
    (eligible (frameOf d t) (maskBits T) x).value = true ↔ x ∈ URMForestLift.Reduction.candidates t T := by
  have hits : (fun i => (touches (frameOf d t) (digits d x.val) i).value) =
      maskBits (incident t x) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [touches_iff hv,maskBits,decide_eq_true_eq]
  have flip (a : Bool) : Bool.xor a true = true ↔ ¬ a = true := by cases a <;> decide
  simp only [eligible,hits,Bool.and_eq_true,lowDegree_iff hm,flip]
  simp only [frameOf,maskBits,decide_eq_true_eq,URMForestLift.Reduction.candidates,mem_filter,mem_sdiff]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.touches_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.touches_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.lowDegree_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.lowDegree_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.eligible_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.eligible_iff
