import MathProofs.HasseJump.AnnotationGuardCost
import MathProofs.HasseJump.AnnotationMixStart
import MathProofs.HasseJump.AnnotationRewireTime

/-! # Joining two numerical reports

Both directed requests use the old tags and slots. The outer list of
occupied labels determines the new slots for every marking level.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire

variable {K I : Type}

def branchRule (b : Bool) : Rule (Ports K) (Bool × Ports K) :=
  ⟨fun i => (b,i),fun _ _ _ => false⟩

def branchRead (e : K → I) (x : Bool × Ports K) := (x.1,portMap e x.2)

def taggedPair (s t : StoreData (Ports K)) :=
  mergeData ((branchRule false).applyStore s) ((branchRule true).applyStore t)

theorem branchRule_eq [DecidableEq I] (e : K → I) (b : Bool) (s : StoreData (Ports K)) :
    storeRead (branchRead e) ((branchRule b).applyStore s) =
      tag b (storeRead (portMap e) s) := by
  have m : Matches (portMap e) (branchRead e) (branchRule b) (branchRule b) :=
    ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  exact m.store s

theorem taggedPair_eq [DecidableEq I] (e : K → I) (s t : StoreData (Ports K)) :
    storeRead (branchRead e) (taggedPair s t) =
      engine.mix (tag false (storeRead (portMap e) s)) (tag true (storeRead (portMap e) t)) := by
  rw [taggedPair,mergeData_eq,branchRule_eq,branchRule_eq]

variable (k : ℕ) (p q : Mask)

def crossData (b : Bool) (x y : Bool × Ports ℕ) :=
  ((b && x.2.2.2) && y.2.2.1) &&
    (bif x.1 then (bif y.1 then false else hasPair k q x.2.1 y.2.1)
     else (bif y.1 then hasPair k p x.2.1 y.2.1 else false))

def clearData (s : BaseData (Bool × Ports ℕ)) (i : Bool × Ports ℕ) : Ports ℕ :=
  (i.2.1,
    i.2.2.1 && !(s.1.any fun j => crossData k p q true j i),
    i.2.2.2 && !(s.1.any fun j => crossData k p q true i j))

def spliceRule (s : BaseData (Bool × Ports ℕ)) : Rule (Bool × Ports ℕ) (Ports ℕ) :=
  ⟨clearData k p q s,crossData k p q⟩

def connectData (s t : StoreData (Ports ℕ)) :=
  let u := taggedPair s t
  (spliceRule k p q u.1).applyStore u

def forkData (s t : Entry ℕ) : Entry ℕ :=
  let u := connectData k p q s.1 t.1
  (u,s.2 && (t.2 && (guardTest k p q s.1 t.1 && roomTest k u)))

variable [NeZero k]

theorem crossData_eq (b : Bool) (x y : Bool × Ports ℕ) :
    crossData k p q b x y = crossBit (maskRead k p) (maskRead k q) b
      (branchRead (colour k) x) (branchRead (colour k) y) := by
  rcases x with ⟨u,x⟩
  rcases y with ⟨v,y⟩
  cases u <;> cases v <;>
    simp only [crossData,branchRead,portMap,crossBit,Bool.cond_true,Bool.cond_false,
      hasPair_eq k,Bool.and_assoc]

private theorem negate (b : Bool) : (!b) = decide (¬ b = true) := by cases b <;> rfl

theorem clearData_eq (s : BaseData (Bool × Ports ℕ)) (i : Bool × Ports ℕ) :
    portMap (colour k) (clearData k p q s i) =
      remaining (maskRead k p) (maskRead k q) (baseRead (branchRead (colour k)) s)
        (branchRead (colour k) i) := by
  let e := branchRead (colour k)
  let edge := crossBit (maskRead k p) (maskRead k q) true
  have incoming : (s.1.any fun j => crossData k p q true j i) =
      occupied (baseRead e s) (fun j => edge j (e i)) := by
    refine Eq.trans ?_ (Tests.any_eq e s (fun j => edge j (e i)))
    exact congrArg s.1.any (funext fun j => crossData_eq k p q true j i)
  have outgoing : (s.1.any fun j => crossData k p q true i j) =
      occupied (baseRead e s) (fun j => edge (e i) j) := by
    refine Eq.trans ?_ (Tests.any_eq e s (fun j => edge (e i) j))
    exact congrArg s.1.any (funext fun j => crossData_eq k p q true i j)
  simp only [clearData,portMap,incoming,outgoing,negate,remaining] <;> rfl

theorem connectData_eq (s t : StoreData (Ports ℕ)) :
    storeRead (portMap (colour k)) (connectData k p q s t) =
      connect (maskRead k p) (maskRead k q)
        (storeRead (portMap (colour k)) s) (storeRead (portMap (colour k)) t) := by
  let e := branchRead (colour k)
  let u := taggedPair s t
  let a := maskRead k p
  let b := maskRead k q
  have m : Matches e (portMap (colour k)) (spliceRule k p q u.1)
      ⟨remaining a b (baseRead e u.1),crossBit a b⟩ :=
    ⟨clearData_eq k p q u.1,crossData_eq k p q⟩
  have h := m.store u
  change _ = engine.remap (remaining a b (storeRead e u).1) (crossBit a b) (storeRead e u) at h
  rw [show storeRead e u = _ from taggedPair_eq (colour k) s t] at h
  exact h

theorem forkData_eq (s t : Entry ℕ) :
    entryRead (colour k) (forkData k p q s t) =
      combine (maskRead k p) (maskRead k q) (entryRead (colour k) s) (entryRead (colour k) t) := by
  simp only [entryRead,forkData,combine,roomTest_eq k,guardTest_eq k,connectData_eq k]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
