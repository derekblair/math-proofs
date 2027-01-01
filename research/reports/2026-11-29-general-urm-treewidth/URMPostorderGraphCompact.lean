import URMPostorderGraphBitmap

/-!
An agreeing rival has exactly the candidate load. Conversely the
candidate survives every comparison with itself. Check these facts
at the local operations, including before competition, so that a
single bitmap for disagreeing rivals suffices. A disagreeing rival
can still have the same load as the candidate.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Compact
open Profiles
variable {t : Nat}

def Valid (x : Key t) :=
  (∀ i, x.1 i ≤ 1) ∧ normal x.2 = x.2 ∧ ∀ y, (y,true) ∈ x.2 ↔ y = x.1

private theorem valid (f : Load t) (xs : List (Entry t)) (le : ∀ i, f i ≤ 1)
    (self : (f,true) ∈ xs) (only : ∀ e ∈ xs, e.2 = true → e.1 = f) :
    Valid (f,normal xs) := by
  refine ⟨le,(Bitmap.valid le xs).2,?_⟩
  intro y
  change (y,true) ∈ normal xs ↔ y = f
  rw [normal_iff]
  constructor
  · exact fun h => only _ h.2 rfl
  · rintro rfl
    exact ⟨le,self⟩

private theorem agrees {x : Key t} (hx : Valid x) {e : Entry t} (m : e ∈ x.2)
    (h : e.2 = true) : e.1 = x.1 := by
  apply (hx.2.2 _).mp
  rw [← h]
  exact m

theorem initialValid (t : Nat) : Valid (initial t) := by
  apply valid (zero t) [(zero t,true)] (fun _ => Nat.zero_le _) List.mem_cons_self
  intro e m _
  exact congrArg Prod.fst (List.mem_singleton.mp m)

theorem forgetValid (i : Fin (t+1)) {x : Key t} (hx : Valid x) :
    Valid (forgetKey i x) := by
  apply valid
  · intro k
    unfold clear
    split
    · exact Nat.zero_le _
    exact hx.1 k
  · exact List.mem_map.mpr ⟨(x.1,true),List.mem_filter.mpr
      ⟨(hx.2.2 _).mpr rfl,decide_eq_true rfl⟩,rfl⟩
  · intro e m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    intro h
    exact congrArg (clear i) (agrees hx (List.mem_filter.mp ha).1 h)

theorem introduceValid (i j : Fin (t+1)) (b : Bool) {x : Key t} (hx : Valid x)
    (le : ∀ k, (introduce i j b x).1 k ≤ 1) : Valid (introduce i j b x) := by
  apply valid _ _ le
  · have m : b ∈ [false,true] := by cases b <;> simp
    refine List.mem_flatMap.mpr ⟨(x.1,true),(hx.2.2 _).mpr rfl,List.mem_map.mpr ⟨b,m,?_⟩⟩
    simp [extend,introduce]
    rfl
  · intro e m
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    intro yes
    change (a.2 && decide (b = c)) = true at yes
    rw [Bool.and_eq_true,decide_eq_true_eq] at yes
    change plusLoad a.1 (Degree.hits c i j) = plusLoad x.1 (Degree.hits b i j)
    rw [agrees hx ha yes.1,yes.2]

theorem combineValid {x y : Key t} (hx : Valid x) (hy : Valid y)
    (le : ∀ k, (combine x y).1 k ≤ 1) : Valid (combine x y) := by
  apply valid _ _ le
  · exact List.mem_flatMap.mpr ⟨(x.1,true),(hx.2.2 _).mpr rfl,
      List.mem_map.mpr ⟨(y.1,true),(hy.2.2 _).mpr rfl,rfl⟩⟩
  · intro e m
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    intro yes
    change (a.2 && b.2) = true at yes
    rw [Bool.and_eq_true] at yes
    change plusLoad a.1 b.1 = plusLoad x.1 y.1
    rw [agrees hx ha yes.1,agrees hy hb yes.2]

abbrev size (t : Nat) := t+1+2^(t+1)

def flags (xs : List (Entry t)) := (loads t).map fun y => decide ((y,false) ∈ xs)

def vector (xs : List (Entry t)) : BitVec (2^(t+1)) :=
  (BitVec.ofBoolListLE (flags xs)).cast (by rw [flags,List.length_map,(sizes t).1])

def encode (x : Key t) : BitVec (size t) := Feasible.pack x.1 ++ vector x.2

def decode (x : BitVec (size t)) : Key t :=
  let f := (Feasible.read (x.extractLsb' (2^(t+1)) (t+1))).load
  let rivals := Bitmap.select (loads t) (word (x.extractLsb' 0 (2^(t+1))))
  (f,((loads t).filter fun y => decide (y = f)).map (·,true) ++ rivals.map (·,false))

private theorem read (xs : List (Entry t)) : word (vector xs) = flags xs := by
  have uncast {a b : Nat} (eq : a = b) (v : BitVec a) : word (v.cast eq) = word v := by
    subst b
    rfl
  rw [vector,uncast,Bitmap.inverse]

theorem recover {x : Key t} (ok : Valid x) : decode (encode x) = x := by
  have agree : ((loads t).filter fun y => decide (y = x.1)) =
      ((loads t).filter fun y => decide ((y,true) ∈ x.2)) :=
    List.filter_congr fun y _ => decide_eq_decide.mpr (ok.2.2 y).symm
  simp only [decode,encode,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,Feasible.recover ok.1,read,flags,Bitmap.select_map,agree]
  have eq := ok.2.1
  rw [normal,catalog,List.filter_append,List.filter_map,List.filter_map] at eq
  exact Prod.ext rfl eq

theorem inject {x y : Key t} (a : Valid x) (b : Valid y) : encode x = encode y ↔ x = y :=
  ⟨fun eq => (recover a).symm.trans ((congrArg decode eq).trans (recover b)),congrArg encode⟩

end URMBitRun.Graph.Compact

#print axioms URMBitRun.Graph.Compact.initialValid
#print axioms URMBitRun.Graph.Compact.forgetValid
#print axioms URMBitRun.Graph.Compact.introduceValid
#print axioms URMBitRun.Graph.Compact.combineValid
#print axioms URMBitRun.Graph.Compact.recover
#print axioms URMBitRun.Graph.Compact.inject
