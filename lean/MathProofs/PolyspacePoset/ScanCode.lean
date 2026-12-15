import MathProofs.PolyspacePoset.ForkCode

/-! Compile the list cursor in exactly its serial order. Only the
chosen branch of an ideal test runs. The charge for probing rejected
subsets is kept separate from the charge for evaluating accepted ones. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

variable {α β γ : Type} {n a s d t u : ℕ} {p : Machine.Matrix n} {v : Bool} {m : Memory}
  {q : List (Point p)} {Q : Finset (Point p)}

theorem visit_map (v : β → γ) (f : List α → β → β) (g : List α → γ → γ)
    (e : ∀ l z, v (f l z) = g l (v z)) (ys l : List α) (z : β) :
    v (Serial.visit f ys l z) = Serial.visit g ys l (v z) := by
  induction ys generalizing l z with
  | nil => exact e _ _
  | cons x ys ih => rw [Serial.visit,Serial.visit,ih,ih]

def enumerateCode (q : List (Point p)) (init : Code) (body : List (Point p) → Code) :=
  Serial.visit (fun l z => Code.seq z (body l))
    ((numbered p).filter (contains (labels p) q)) [] init

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

def price (Q : Finset (Point p)) (d u : ℕ) (f : Finset (Point p) → ℕ)
    (L : Finset (Point p)) := u + if test Q d L then f L else 0

theorem scan_price (hq : Enumerates q Q) (d t u : ℕ) (f : Finset (Point p) → ℕ) :
    let ys := (numbered p).filter (contains (labels p) q)
    scan (fun L z => z + price Q d u f L) ys ∅ t =
      t + (2^Q.card*u + ∑ L ∈ ideals Q d, f L) := by
  let ys := (numbered p).filter (contains (labels p) q)
  have eq : ys.toFinset = Q := by
    ext x
    simp [ys,contains_eq,hq.mem,List.mem_toFinset.mp (numbered_all p x)]
  have h := scan_sum (Q := Q) (fun L z => z + price Q d u f L) id (price Q d u f)
    (fun _ _ _ => rfl) ys ((numbered_nodup p).filter _) eq.le ∅ (empty_subset _) t
  rw [eq] at h
  simpa only [id,price,empty_union,sum_add_distrib,sum_const,card_powerset,smul_eq_mul,
    ← sum_filter,ideals,powersetCard_eq_filter,filter_filter,test] using h

def Recorded (valid : α → Prop) (pack : α → List Bool) (a s : ℕ) (m : Memory)
    (x : Serial.Run α) (c : Code) (t : ℕ) :=
  valid x.out ∧ Returns m a (pack x.out) t s (run c m)

abbrev Stored (p : Machine.Matrix n) := Recorded (α := Table p) Serial.Fits image

theorem enumerate_ok {valid : α → Prop} {pack : α → List Bool} (pm : Reads v m p) (db : n*n ≤ a) (hq : Enumerates q Q)
    (body : List (Point p) → Code) (f : List (Point p) → Serial.Run α → Serial.Run α)
    (cost : Finset (Point p) → ℕ) {init : Code} {z : Serial.Run α}
    (start : Recorded valid pack a s m z init t)
    (step : ∀ l L, Enumerates l L → L ⊆ Q → ∀ r, Reads v r p → ∀ w : Serial.Run α,
      valid w.out → Holds r a (pack w.out) →
      Recorded valid pack a s r (if accepts (labels p) q d l then f l w else w)
        (body l) (price Q d u cost L)) :
    Recorded valid pack a s m (search n (labels p) (numbered p) q d f z) (enumerateCode q init body)
      (t + (2^Q.card*u + ∑ L ∈ ideals Q d, cost L)) := by
  let ys := (numbered p).filter (contains (labels p) q)
  have sub : ys.toFinset ⊆ Q := fun _ h =>
    hq.mem.mp ((contains_eq ..).mp (List.mem_filter.mp (List.mem_toFinset.mp h)).2)
  let g := fun (l : List (Point p)) (w : Serial.Run α) =>
    if accepts (labels p) q d l then f l w else w
  let j := fun (l : List (Point p)) (w : Code) => Code.seq w (body l)
  let pair := fun l (b : Serial.Run α × Code) => (g l b.1, j l b.2)
  have h : ∀ l L, Enumerates l L → L ⊆ Q → ∀ (b : Serial.Run α × Code) v,
      Recorded valid pack a s m b.1 b.2 v → Recorded valid pack a s m (pair l b).1 (pair l b).2
        (v + price Q d u cost L) := by
    rintro l L hl sl ⟨w,c⟩ v ⟨fw,hw⟩
    obtain ⟨fit,ok⟩ := step l L hl sl _ (input_agree pm hw.pre db) w fw hw.out
    exact ⟨fit,(hw.next ok).weaken le_rfl (max_le le_rfl le_rfl)⟩
  have e := visits ((numbered_nodup p).filter _) sub (l := []) (L := ∅) (by rfl)
    (empty_subset _) (disjoint_empty_right _) (fun b v => Recorded valid pack a s m b.1 b.2 v)
    pair (fun L v => v + price Q d u cost L) h (a := (z,init)) (b := t) start
  rw [visit_map Prod.fst pair g (fun _ _ => rfl),visit_map Prod.snd pair j (fun _ _ => rfl),
    scan_price hq] at e
  exact e

end PolyspacePoset.Store
