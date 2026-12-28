import MathProofs.DyadicRank.LinkedHeads

/-! Fuse the right fold over two-step walks with the two neighbor
loops. No list of events is constructed. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Route (Panel)
variable {n : ℕ}

def visit (x : Fin n) (t : Key n) (r : Bin n) : Bin n :=
  let s := {r with visits := r.visits+1}
  if t.1 ≠ x ∧ t.1 ≠ t.2 then insertNode t.1 t.2 s else s

def start (n : ℕ) (h : Heads n) : Bin n := ⟨h,#[],#[],0⟩

def gatherKeys (b : Panel n) (x : Fin n) (xs : List (Fin n)) (h : Heads n) :=
  xs.foldr (fun a r => (keys b a).foldr (fun y => visit x (a,y)) r) (start n h)

def gather (b : Panel n) (x : Fin n) (h : Heads n) := gatherKeys b x (keys b x) h

private theorem fold_targets {S : Type} (step : Key n → S → S) (a : Fin n)
    (ys : List (Fin n)) (r : S) :
    ys.foldr (fun y => step (a,y)) r = (ys.map fun y => (a,y)).foldr step r := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih]

theorem fold_visits {S : Type} (step : Key n → S → S) (f : Fin n → List (Fin n))
    (xs : List (Fin n)) (r : S) :
    xs.foldr (fun a s => (f a).foldr (fun y => step (a,y)) s) r =
      (expand f xs).foldr step r := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have he : expand f (a::xs) = (f a).map (fun y => (a,y)) ++ expand f xs := by
      simp only [expand,List.flatMap_cons]
    rw [he,List.foldr_append,List.foldr_cons,ih,fold_targets]

theorem fold_sources (x : Fin n) (f : Fin n → List (Fin n)) (xs : List (Fin n))
    (r : Bin n) :
    xs.foldr (fun a s => (f a).foldr (fun y => visit x (a,y)) s) r =
      (expand f xs).foldr (visit x) r :=
  fold_visits (visit x) f xs r

def accepted (x : Fin n) : List (Key n) → ℕ
  | [] => 0
  | (a,y)::ts =>
    if a ≠ x ∧ a ≠ y then accepted x ts + 1 else accepted x ts

theorem accepted_le (x : Fin n) (ts : List (Key n)) : accepted x ts ≤ ts.length := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    rw [accepted,List.length_cons]
    split <;> omega

theorem fold_spec (x : Fin n) (ts : List (Key n)) (hd : ts.Nodup)
    {h : Heads n} (hh : Blank n h) :
    let r := ts.foldr (visit x) (start n h)
    Represents r (group x ts) ∧ r.visits = ts.length ∧ r.nodes.size = accepted x ts := by
  induction ts with
  | nil =>
    refine ⟨⟨hh.1,rfl,?_,?_,?_⟩,rfl,rfl⟩
    · intro y
      simp [start,hh.2,group,images]
    · intro y
      simp [start,hh.2,group,images,Chain]
    · simp [start,nodeAt]
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    have ht := (List.nodup_cons.mp hd).2
    specialize ih ht
    let r := ts.foldr (visit x) (start n h)
    let s : Bin n := {r with visits := r.visits+1}
    have hs : Represents s (group x ts) :=
      ⟨ih.1.width,ih.1.order,ih.1.count,ih.1.links,ih.1.back⟩
    by_cases he : a ≠ x ∧ a ≠ y
    · have hd' := (ids_le (group_nodup x ((a,y)::ts) hd y)).trans_lt (Packed.vertex_fit n)
      rw [group,ite_eq_left he,read_record,ite_eq_left rfl,List.length_cons] at hd'
      have hi : s.nodes.size < 2^Packed.headWidth n :=
        ih.2.2.trans_lt ((accepted_le x ts).trans_lt (pairs_fit ht))
      simp only [List.foldr_cons,visit,ite_eq_left he,group,accepted,List.length_cons]
      refine ⟨hs.insert a y hd' hi,congrArg Nat.succ ih.2.1,?_⟩
      simp only [insertNode,Array.size_push,ih.2.2]
    · simp only [List.foldr_cons,visit,ite_eq_right he,group,accepted,List.length_cons]
      exact ⟨hs,congrArg Nat.succ ih.2.1,ih.2.2⟩

theorem gather_spec (b : Panel n) (x : Fin n) (hd : (events b x).Nodup)
    {h : Heads n} (hh : Blank n h) :
    let r := gather b x h
    Represents r (group x (events b x)) ∧ r.visits = (events b x).length ∧
      r.nodes.size = accepted x (events b x) := by
  rw [gather,gatherKeys,fold_sources]
  exact fold_spec x (events b x) hd hh

end DyadicRank.Sieve.Pinned.Discovery.Linked
