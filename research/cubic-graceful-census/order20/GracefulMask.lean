import GracefulCheck
import GracefulDirect
import Init.Data.Nat.Bitwise.Lemmas

namespace CubicGraceful

def distinctMask : List Nat → Option Nat
  | [] => some 0
  | x::xs =>
    match distinctMask xs with
    | none => none
    | some s => if s.testBit x then none else some (s ||| 2^x)

theorem distinctMask_sound {xs : List Nat} {m : Nat} (h : distinctMask xs = some m) :
    xs.Nodup ∧ ∀ t, m.testBit t = true ↔ t ∈ xs := by
  induction xs generalizing m with
  | nil =>
    simp [distinctMask] at h
    subst m
    simp
  | cons x xs ih =>
    cases hm : distinctMask xs with
    | none => simp [distinctMask,hm] at h
    | some mask =>
      obtain ⟨hn,ht⟩ := ih hm
      by_cases hx : mask.testBit x = true
      · simp [distinctMask,hm,hx] at h
      · have hx0 : mask.testBit x = false := by simpa using hx
        have hnmem : x ∉ xs := fun hm => hx ((ht x).mpr hm)
        simp [distinctMask,hm,hx0] at h
        subst m
        refine ⟨List.nodup_cons.mpr ⟨hnmem,hn⟩,?_⟩
        intro t
        rw [Nat.testBit_or,Nat.testBit_two_pow, Bool.or_eq_true, ht]
        simp [eq_comm, or_comm]

def FastCertified (n m : Nat) (L E : List Nat) : Bool :=
  L.length == n && E.length == m &&
  (distinctMask L).isSome && (L.all fun x => x ≤ m) &&
  (E.all fun e => e / 32 < n && e % 32 < n) &&
  let D:=edgeDists E L
  (distinctMask D).isSome && (D.all fun d => 1 ≤ d && d ≤ m)

def FastAllCertified (n m : Nat) (data : List (List Nat × List Nat)) : Bool :=
  data.all fun (l,e) => FastCertified n m l e

theorem fast_sound {n m : Nat} {L E : List Nat} (h : FastCertified n m L E = true) :
    RawCertified n m L E := by
  simp only [FastCertified, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  rcases h with ⟨hL,hE,hLM,hLV,hEV,hDM,hDV⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hLM
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hDM
  exact ⟨hL,hE,(distinctMask_sound ha).1,hLV,hEV,(distinctMask_sound hb).1,hDV⟩

theorem fast_all_sound {n m : Nat} {data : List (List Nat × List Nat)}
    (h : FastAllCertified n m data = true) :
    ∀ entry ∈ data, RawCertified n m entry.1 entry.2 := by
  intro entry hentry
  exact fast_sound ((List.all_eq_true.mp h) entry hentry)

end CubicGraceful
#print axioms CubicGraceful.distinctMask_sound
#print axioms CubicGraceful.fast_all_sound
