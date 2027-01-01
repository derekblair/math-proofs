import URMPostorderGraphFan

/-!
Identify the three physical files and all their counts with the five
ordered lists used by the recursive calls. All list operations here
are specifications. The underlying step function is Fan.step.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Children
open URMSeparator
open Reply (ids)
open Links (Tape)
open Scatter (Bank add)
variable {p : Nat}

structure Jobs (p : Nat) where
  bag : List (BitVec p)
  lb : List (BitVec p)
  li : List (BitVec p)
  rb : List (BitVec p)
  ri : List (BitVec p)

def file (X I : List (BitVec p)) : Scatter.File :=
  ⟨(X++I).length,X.length,I.length,Dict.file (X++I)⟩

def Jobs.bank (j : Jobs p) : Bank :=
  ⟨file j.bag [],file j.lb j.li,file j.rb j.ri⟩

def Jobs.read (j : Jobs p) : First.Fork :=
  ⟨ids j.bag,ids j.lb,ids j.li,ids j.rb,ids j.ri⟩

def code (D : List Nat) (f : Nat → Bool) (x : BitVec p) :=
  (decide (x.toNat ∈ D),f x.toNat)

def keep (D : List Nat) (x : BitVec p) := decide (x.toNat ∉ D)
def onSide (D : List Nat) (f : Nat → Bool) (b : Bool) (x : BitVec p) :=
  keep D x && (f x.toNat == b)

def jobs (Z B R : List (BitVec p)) (D : List Nat) (f : Nat → Bool) : Jobs p :=
  let del := Z ++ (B++R).filter (fun x => decide (x.toNat ∈ D))
  ⟨del ++ B.filter (keep D),del ++ B.filter (onSide D f true),R.filter (onSide D f true),
    del ++ B.filter (onSide D f false),R.filter (onSide D f false)⟩

private theorem add_file (X I : List (BitVec p)) :
    file X I = add true X (add false I Scatter.empty) := by
  simp [file,add,Scatter.put,Scatter.empty,Dict.file,Nat.add_comm]

private theorem add_append (X Y : List (BitVec p)) (a : Scatter.File) :
    add true (X++Y) a = add true X (add true Y a) := by
  simp [add,Scatter.put,Dict.file,Nat.add_comm,Nat.add_left_comm]

private theorem select (D : List Nat) (f : Nat → Bool) (h : Bool) :
    Fan.sides h (code (p := p) D f) =
      fun x => Scatter.Mask.mk (h && keep D x) (onSide D f true x) (onSide D f false x) := by
  funext x
  by_cases e : x.toNat ∈ D <;> cases a : f x.toNat <;>
    simp [Fan.sides,Spool.side,Spool.skip,code,keep,onSide,e,a]

private theorem extras (D : List Nat) (f : Nat → Bool) :
    Fan.cuts (code (p := p) D f) =
      fun x => let b := decide (x.toNat ∈ D); Scatter.Mask.mk b b b := by
  funext x
  by_cases e : x.toNat ∈ D <;>
    simp [Fan.cuts,Spool.extra,Spool.all,Spool.skip,code,e]

theorem physical (Z B R : List (BitVec p)) (D : List Nat) (f : Nat → Bool) :
    Fan.result Z B R (code D f) = (jobs Z B R D f).bank := by
  have all : Z.filter (fun _ => true) = Z := List.filter_eq_self.mpr (by simp)
  have none : R.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [Fan.result,select,extras,Scatter.block,Spool.all,Scatter.blank,
    Jobs.bank,jobs,add_file,add_append,all,none]

private theorem sub (V : List Nat) (t : Tape) : Recover.decode V t ⊆ V := by
  induction V generalizing t with
  | nil => cases t <;> exact List.Subset.refl _
  | cons x V ih =>
    cases t with
    | nil => exact List.nil_subset _
    | cons a t =>
      rw [Recover.decode]
      split
      · exact List.cons_subset_cons _ (ih t)
      · exact fun _ m => List.mem_cons_of_mem _ (ih t m)

/-- On the distinct survivor file the first bit tests extra deletion. -/
private theorem flags (V : List Nat) (t : Tape) (f : Nat → Bool) (nd : V.Nodup)
    (side : t.map Prod.snd = V.map f) :
    t = V.map (fun x => (decide (x ∈ Recover.decode V t), f x)) := by
  induction V generalizing t with
  | nil => cases t <;> simp_all
  | cons x V ih =>
    cases t with
    | nil => contradiction
    | cons a t =>
      obtain ⟨b,c⟩ := a
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨rfl,eq⟩ := List.cons.inj side
      have notin : x ∉ Recover.decode V t := fun h => miss (sub _ _ h)
      have tail := ih t nd eq
      cases b with
      | false => simp [Recover.decode,notin,tail.symm]
      | true =>
        simp only [Recover.decode,ite_true,List.map_cons,List.cons.injEq]
        refine ⟨by simp,tail.trans (List.map_congr_left ?_)⟩
        intro y hy
        have ne : y ≠ x := by intro e; exact miss (e ▸ hy)
        simp [ne]

private theorem encoded (Z V : List Nat) (t : Tape) (f : Nat → Bool) (nd : V.Nodup)
    (dis : ∀ x ∈ V, x ∉ Z) (side : t.map Prod.snd = V.map f) :
    t = V.map fun x => (decide (x ∈ Z ++ Recover.decode V t), f x) := by
  refine (flags V t f nd side).trans (List.map_congr_left ?_)
  intro x hx
  simp [dis x hx]

private theorem decode (V D : List Nat) (f : Nat → Bool) :
    Recover.decode V (V.map fun x => (decide (x ∈ D), f x)) =
      V.filter (fun x => decide (x ∈ D)) := by
  induction V with
  | nil => rfl
  | cons x V ih => rw [List.map_cons,Recover.decode,ih,List.filter_cons]

private theorem skipZ (W Z D : List Nat) (sub : Z ⊆ D) (a : Nat → Bool) :
    ((W.filter fun x => decide (x ∉ Z)).filter fun x => decide (x ∉ D) && a x) =
      W.filter (fun x => decide (x ∉ D) && a x) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases d : x ∈ D
  · simp [d]
  · have z : x ∉ Z := fun h => d (sub h)
    simp [z]

private theorem read (U Z B : List (BitVec p)) (q : Nat) (D : List Nat) (f : Nat → Bool)
    (pre : ids B = (ids (U.take q)).filter (fun x => decide (x ∉ ids Z)))
    (del : ids Z ++ (ids (B++U.drop q)).filter (fun x => decide (x ∈ D)) = D) :
    (jobs Z B (U.drop q) D f).read = First.fork (ids U) q D f := by
  have sub : ids Z ⊆ D := fun _ h => del ▸ List.mem_append_left _ h
  have bag := skipZ (ids (U.take q)) (ids Z) D sub (fun _ => true)
  simp only [Bool.and_true] at bag
  have border (b : Bool) := skipZ (ids (U.take q)) (ids Z) D sub (fun x => f x == b)
  have d : ids (Z ++ (B++U.drop q).filter (fun x => decide (x.toNat ∈ D))) = D := by
    rw [ids,List.map_append]
    rw [ids,ids,List.filter_map] at del
    exact del
  have eq : ids (U.take q) = (ids U).take q := List.map_take
  have drop : ids (U.drop q) = (ids U).drop q := List.map_drop
  have top : ids (B.filter (keep D)) = ((ids U).take q).filter (fun x => decide (x ∉ D)) := by
    rw [← eq,← bag,← pre,ids,ids,List.filter_map]
    rfl
  have piece (X : List (BitVec p)) (b : Bool) :
      ids (X.filter (onSide D f b)) = Build.slice D f b (ids X) := by
    rw [Build.slice,ids,ids,List.filter_map]
    rfl
  have side (b : Bool) :
      ids (B.filter (onSide D f b)) = Build.slice D f b ((ids U).take q) := by
    rw [piece,pre,← eq]
    exact border b
  have append (X Y : List (BitVec p)) : ids (X++Y) = ids X ++ ids Y := List.map_append
  simp only [First.fork,Build.top,Build.border,jobs,Jobs.read,append]
  rw [append] at d
  rw [d,top,side,side,piece,piece,drop]

def time (p k d : Nat) := Fan.time p k d d

theorem pass {U : List (BitVec p)} {k : Nat} {D : List Nat} {f : Nat → Bool}
    {z n : Nat} {g i bits : Tape} (nd : (ids U).Nodup) (large : 3*k+1 ≤ U.length)
    (ok : Separate.Correct U (3*k+1) (.found z g n i bits) (some (D,f))) :
    ∃ j : Jobs p, j.read = First.fork (ids U) (3*k+1) D f ∧
      Fan.time p k U.length n ≤ time p k U.length ∧
      Span Fan.step Fan.credit (Fan.space p k U.length)
        (Fan.start p k z g n i bits) (Fan.time p k U.length n) (Fan.finish p k j.bank) := by
  obtain ⟨Z,V,t,_,sv,cover,⟨B,rfl,len,pre⟩,eq,del,side⟩ := ok
  cases eq
  let R := U.drop (3*k+1)
  let V := B ++ R
  have dis : ∀ x ∈ ids V, x ∉ ids Z := by
    intro x hx
    rw [cover] at hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have tag := encoded (ids Z) (ids V) bits f (nd.sublist (sv.map _)) dis side
  rw [del] at tag
  have same : bits = V.map (code D f) := by rw [tag,ids,List.map_map]; rfl
  have rem := decode (ids V) D f
  rw [← tag] at rem
  rw [rem] at del
  rw [List.length_take,Nat.min_eq_left large] at len
  have sz : Z.length+V.length = U.length := by
    rw [show V = B ++ U.drop (3*k+1) from rfl,List.length_append,List.length_drop]; omega
  have r := Fan.pass k Z B R (code D f) len
  dsimp only at r
  rw [physical,sz,← same] at r
  refine ⟨jobs Z B R D f,read U Z B _ D f pre del,?_,r⟩
  unfold time Fan.time
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right sv.length_le _)) _

end URMBitRun.Graph.Children

#print axioms URMBitRun.Graph.Children.physical
#print axioms URMBitRun.Graph.Children.pass
