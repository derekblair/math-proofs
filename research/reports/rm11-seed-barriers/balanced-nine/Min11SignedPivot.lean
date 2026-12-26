import Lean

namespace Min11SignedPivot
abbrev Key := BitVec 7
abbrev Choice := Key × Nat

inductive Select (allowed : Key → Nat → Prop) : List Key → List Choice → Prop
  | nil : Select allowed [] []
  | skip (x : Key) : Select allowed xs ys → Select allowed (x::xs) ys
  | take (x : Key) (w : Nat) : allowed x w → Select allowed xs ys →
      Select allowed (x::xs) ((x,w)::ys)

def costSum (cost : Key → Nat) (ys : List Choice) := (ys.map (fun x => cost x.1)).sum
def pivotSum (ys : List Choice) := (ys.map Prod.snd).sum
def keySum (ys : List Choice) (a : Key) := ys.foldl (fun s x => s ^^^ x.1) a

def reach (cost : Key → Nat) (allowed : Key → Nat → Prop) :
    List Key → Nat → Nat → Nat → Key → Key → Prop
  | [], n, q, b, a, t => n = 0 ∧ q = 0 ∧ b = 0 ∧ a = t
  | x::xs, n, q, b, a, t =>
      reach cost allowed xs n q b a t ∨
      ∃ w, allowed x w ∧ 0 < n ∧ cost x ≤ q ∧ w ≤ b ∧
        reach cost allowed xs (n-1) (q-cost x) (b-w) (a ^^^ x) t

theorem reach_of_select {allowed : Key → Nat → Prop} {xs ys}
    (h : Select allowed xs ys) (cost : Key → Nat) (a : Key) :
    reach cost allowed xs ys.length (costSum cost ys) (pivotSum ys) a (keySum ys a) := by
  induction h generalizing a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | skip x _ ih => exact Or.inl (ih a)
  | take x w hw _ ih =>
    refine Or.inr ⟨w,hw,by simp,?_,?_,?_⟩
    · simp [costSum]
    · simp [pivotSum]
    · simpa [costSum, pivotSum, keySum] using ih (a ^^^ x)

theorem select_of_reach (cost : Key → Nat) (allowed : Key → Nat → Prop) {xs}
    {n q b : Nat} {a t : Key} (h : reach cost allowed xs n q b a t) :
    ∃ ys, Select allowed xs ys ∧ ys.length = n ∧
      costSum cost ys = q ∧ pivotSum ys = b ∧ keySum ys a = t := by
  induction xs generalizing n q b a t with
  | nil =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨[],.nil,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rcases h with h | ⟨w,hw,hn,hq,hb,h⟩
    · obtain ⟨ys,hs,hlen,hcost,hpivot,hkey⟩ := ih h
      exact ⟨ys,.skip x hs,hlen,hcost,hpivot,hkey⟩
    · obtain ⟨ys,hs,hlen,hcost,hpivot,hkey⟩ := ih h
      refine ⟨(x,w)::ys,.take x w hw hs,?_,?_,?_,hkey⟩
      · simp only [List.length_cons]
        omega
      · simp [costSum] at hcost ⊢
        omega
      · simp [pivotSum] at hpivot ⊢
        omega

theorem rejected_excludes (cost : Key → Nat) (allowed : Key → Nat → Prop)
    (avail : Nat → Nat → Key → Prop) {xs ys}
    (h : Select allowed xs ys) (a : Key)
    (missing : ∀ q b t, avail q b t → ¬ reach cost allowed xs ys.length q b a t) :
    ¬ avail (costSum cost ys) (pivotSum ys) (keySum ys a) := by
  intro ha
  exact (missing _ _ _ ha) (reach_of_select h cost a)

end Min11SignedPivot
#print axioms Min11SignedPivot.reach_of_select
#print axioms Min11SignedPivot.select_of_reach
#print axioms Min11SignedPivot.rejected_excludes
