import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DirectExtensionEnumeration

def branches (R : Nat → Nat → Bool) (l : List Nat) : List Nat :=
  l.filter (fun a => (l.erase a).all (fun b => !(R b a)))
def enum (R : Nat → Nat → Bool) : Nat → List Nat → List (List Nat)
  | 0, l => if l.isEmpty then [[]] else []
  | k+1, l => if l.isEmpty then [[]] else
      (branches R l).flatMap (fun a => (enum R k (l.erase a)).map (a::·))
theorem spec (R : Nat → Nat → Bool) (k : Nat) (l w : List Nat)
    (hlen : l.length ≤ k) :
    w ∈ enum R k l ↔ w.Perm l ∧ w.Pairwise (fun a b => R b a = false) := by
  induction k generalizing l w with
  | zero =>
    have he : l = [] := by simpa using hlen
    subst l
    constructor
    · intro hw
      have he : w = [] := by simpa [enum] using hw
      simp [he]
    · intro hw
      simp [enum, hw.1.eq_nil]
  | succ k ih =>
    by_cases hnil : l = []
    · subst l
      constructor
      · intro hw
        have he : w = [] := by simpa [enum] using hw
        simp [he]
      · intro hw
        simp [enum, hw.1.eq_nil]
    · have hb : l.isEmpty = false := by cases l <;> simp_all
      rw [enum, if_neg (by simp [hb])]
      constructor
      · intro hw
        obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
        have hA := List.mem_filter.mp ha
        have hl' : (l.erase a).length ≤ k := by
          rw [List.length_erase_of_mem hA.1]
          omega
        obtain ⟨hp,hq⟩ := (ih _ _ hl').mp hv
        refine ⟨(hp.cons _).trans (List.perm_cons_erase hA.1).symm, List.pairwise_cons.mpr ⟨?_,hq⟩⟩
        intro b hb
        have hb' := hp.mem_iff.mp hb
        have hr := List.all_eq_true.mp hA.2 _ hb'
        simpa using hr
      · rintro ⟨hp,hq⟩
        cases w with
        | nil => exact (hnil hp.symm.eq_nil).elim
        | cons a v =>
          have ha : a ∈ l := hp.mem_iff.mp (by simp)
          have hvp : v.Perm (l.erase a) := by simpa using hp.erase a
          have hl' : (l.erase a).length ≤ k := by
            rw [List.length_erase_of_mem ha]
            omega
          have hpair := List.pairwise_cons.mp hq
          refine List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨ha,?_⟩,?_⟩
          · apply List.all_eq_true.mpr
            intro b hb
            have hh := hpair.1 b (hvp.mem_iff.mpr hb)
            simpa [hh]
          · exact List.mem_map.mpr ⟨v,(ih _ _ hl').mpr ⟨hvp,hpair.2⟩,rfl⟩

theorem distinct (R : Nat → Nat → Bool) (k : Nat) (l : List Nat) (hn : l.Nodup) :
    (enum R k l).Nodup := by
  induction k generalizing l with
  | zero =>
    by_cases hh : l.isEmpty = true <;> simp [enum, hh]
  | succ k ih =>
    by_cases hh : l.isEmpty = true
    · simp [enum,hh]
    · rw [enum, if_neg hh, List.nodup_flatMap]
      refine ⟨?_,?_⟩
      · intro a ha
        exact (ih _ (hn.erase _)).map (fun _ _ h => (List.cons.inj h).2)
      · have hB : (branches R l).Nodup := hn.filter _
        exact hB.imp (fun {a b} h => by
          intro w hw hw'
          obtain ⟨x,_,ex⟩ := List.mem_map.mp hw
          obtain ⟨y,_,ey⟩ := List.mem_map.mp hw'
          exact h (List.cons.inj (ex.trans ey.symm)).1)
#print axioms spec
#print axioms distinct
end DirectExtensionEnumeration

namespace OneOverlapEleven
def labels : List Nat := List.range 11
def designated : List Nat := [0,1,2,3]
def isD (a : Nat) : Bool := decide (4 ≤ a ∧ a ≤ 8)
def isU (a : Nat) : Bool := decide (9 ≤ a ∧ a ≤ 10)
def precedes (a b : Nat) : Bool :=
  (isD a && isD b && decide (a < b)) ||
  (isU a && isU b && decide (a < b)) ||
  (isD a && isU b) ||
  (isD a && designated.contains b && (decide (a ≤ 6 ∧ 1 ≤ b) || decide (2 ≤ b))) ||
  (designated.contains a && isU b && decide (a ≤ 2))
def omissions (x : Nat) : List Nat :=
  designated.filter (fun y => !(precedes x y || precedes y x))
theorem actualPosetData :
    (labels.all (fun a => !(precedes a a))) = true ∧
    (labels.all (fun a => labels.all (fun b => labels.all (fun c =>
      !(precedes a b && precedes b c) || precedes a c)))) = true ∧
    (designated.all (fun a => designated.all (fun b => !(precedes a b)))) = true ∧
    (([4,5,6,7,8] : List Nat).map omissions) = [[0],[0],[0],[0,1],[0,1]] ∧
    (([9,10] : List Nat).map omissions) = [[3],[3]] := by decide +kernel
def words := DirectExtensionEnumeration.enum precedes 11 labels
theorem wordsSpecification (w : List Nat) :
    w ∈ words ↔ w.Perm labels ∧ w.Pairwise (fun a b => precedes b a = false) :=
  DirectExtensionEnumeration.spec precedes 11 labels w (by decide +kernel)
theorem wordsDistinct : words.Nodup :=
  DirectExtensionEnumeration.distinct precedes 11 labels (by decide +kernel)
def before (a b : Nat) : List Nat → Bool
  | [] => false
  | x::xs => if x == a then true else if x == b then false else before a b xs
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def forward := pairs.map (fun (a,b) => (words.filter (before a b)).length)
theorem actualCounts : words.length = 154 ∧ forward = [104,126,136,111,127,109] := by
  decide +kernel
theorem noDesignatedBalanced :
    forward.all (fun c => decide (2*words.length < 3*c)) = true := by
  rw [actualCounts.1,actualCounts.2]
  decide
#print axioms wordsSpecification
#print axioms wordsDistinct
#print axioms actualPosetData
#print axioms actualCounts
#print axioms noDesignatedBalanced
end OneOverlapEleven

namespace TwoOverlapsFifteen
def labels : List Nat := List.range 15
def designated : List Nat := [0,1,2,3,4]
def isD (a : Nat) : Bool := decide (5 ≤ a ∧ a ≤ 9)
def isU (a : Nat) : Bool := decide (10 ≤ a ∧ a ≤ 14)
def precedes (a b : Nat) : Bool :=
  (isD a && isD b && decide (a < b)) ||
  (isU a && isU b && decide (a < b)) ||
  (isD a && isU b) ||
  (isD a && designated.contains b && (decide (a ≤ 7 ∧ 1 ≤ b) || decide (2 ≤ b))) ||
  (designated.contains a && isU b && (decide (a ≤ 2) || decide (12 ≤ b ∧ a = 3)))
def omissions (x : Nat) : List Nat :=
  designated.filter (fun y => !(precedes x y || precedes y x))
theorem actualPosetData :
    (labels.all (fun a => !(precedes a a))) = true ∧
    (labels.all (fun a => labels.all (fun b => labels.all (fun c =>
      !(precedes a b && precedes b c) || precedes a c)))) = true ∧
    (designated.all (fun a => designated.all (fun b => !(precedes a b)))) = true ∧
    (([5,6,7,8,9] : List Nat).map omissions) = [[0],[0],[0],[0,1],[0,1]] ∧
    (([10,11,12,13,14] : List Nat).map omissions) = [[3,4],[3,4],[4],[4],[4]] := by decide +kernel
def words := DirectExtensionEnumeration.enum precedes 15 labels
theorem wordsSpecification (w : List Nat) :
    w ∈ words ↔ w.Perm labels ∧ w.Pairwise (fun a b => precedes b a = false) :=
  DirectExtensionEnumeration.spec precedes 15 labels w (by decide +kernel)
theorem wordsDistinct : words.Nodup :=
  DirectExtensionEnumeration.distinct precedes 15 labels (by decide +kernel)
def before (a b : Nat) : List Nat → Bool
  | [] => false
  | x::xs => if x == a then true else if x == b then false else before a b xs
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def forward := pairs.map (fun (a,b) => (words.filter (before a b)).length)
theorem actualCounts : words.length = 1374 ∧ forward = [918,1104,1200,1254,969,1119,1200,969,1104,918] := by
  decide +kernel
theorem noDesignatedBalanced :
    forward.all (fun c => decide (2*words.length < 3*c)) = true := by
  rw [actualCounts.1,actualCounts.2]
  decide
#print axioms wordsSpecification
#print axioms wordsDistinct
#print axioms actualPosetData
#print axioms actualCounts
#print axioms noDesignatedBalanced
end TwoOverlapsFifteen
