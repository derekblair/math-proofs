import MathProofs.ATSPCore.Prices

/-! A mathematical trace of the trees at the start of each boundary
scan. Include the last failed search. The solver stores no history. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type}

def scans (w : Table V) (U D : Finset V) : ℕ → Tree V → List (Tree V)
  | 0, _ => []
  | k+1, t => t :: match pick w U t with
    | none => []
    | some (x,y) =>
      let u := raiseDual t (slack w t (x,y))
      if h : owner u D x y then scans w U D k (grow u x y h.choose) else []

def history (w : Table V) (U : Finset V) : List V → List (Tree V)
  | [] => []
  | x::l => history w U l ++ match build w U l with
    | none => []
    | some a => scans w U (insert x l.toFinset) (a.L.card+1) (seed a x)

variable {R U D L : Finset V} {w : Table V} {l : List V} {b : ℤ}

lemma scans_length (w : Table V) (U D : Finset V) (k : ℕ) (t : Tree V) :
    (scans w U D k t).length ≤ k := by
  induction k generalizing t with
  | zero => simp [scans]
  | succ k ih =>
    rw [scans,List.length_cons]
    apply Nat.succ_le_succ
    split
    · simp
    dsimp only
    split
    · exact ih _
    simp

theorem history_length (w : Table V) (U : Finset V) (nd : l.Nodup) :
    (history w U l).length ≤ l.length*(U.card+1) := by
  induction l with
  | nil => simp [history]
  | cons x l ih =>
    have hl := (List.nodup_cons.mp nd).2
    rw [history,List.length_append,List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add (ih hl)
    cases e : build w U l with
    | none => simp
    | some a =>
      have spec := build_spec (w := w) (U := U) hl (Subset.refl _)
      rw [e] at spec
      have good : Good w l.toFinset U l.toFinset a := spec
      exact (scans_length ..).trans (Nat.succ_le_succ (card_le_card good.sub))

lemma Within.mono {d : Dual V} {c : ℤ} (h : Within R U d b) (hc : b ≤ c) : Within R U d c :=
  ⟨fun i hi => (h.1 i hi).trans hc,fun j hj => (h.2 j hj).trans hc⟩

lemma scans_bound {t : Tree V} (price : Priced R U w b) (sub : D ⊆ R)
    (inv : Inv w R U D L t) (init : Within R U t.d b) (hb : 0 ≤ b) (k : ℕ) :
    ∀ z ∈ scans w U D k t, Within R U z.d (4^k*b) := by
  induction k generalizing t b with
  | zero => simp [scans]
  | succ k ih =>
    intro z hz
    rw [scans,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact init.mono (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num)))
    cases hp : pick w U t with
    | none => simp [hp] at hz
    | some p =>
      obtain ⟨x,y⟩ := p
      let u := raiseDual t (slack w t (x,y))
      obtain ⟨inv',hx,hy,hn,h,eq⟩ := raise_inv inv sub hp
      have d : Within R U u.d (4*b) := raise_bound price init (sub (inv'.rows hx)) hy
      rw [hp] at hz
      change z ∈ (if o : owner u D x y then scans w U D k (grow u x y o.choose) else []) at hz
      split at hz
      next o =>
        have step := grow_inv inv' hx hn h eq o.choose_spec.1 o.choose_spec.2
        rw [pow_succ,mul_assoc]
        exact ih (fun i hi j hj => (price i hi j hj).trans (by omega)) step d (by omega) z hz
      contradiction

theorem history_bound (price : Priced R U w b) (hb : 0 ≤ b) (nd : l.Nodup)
    (sub : l.toFinset ⊆ R) : ∀ z ∈ history w U l,
      Within R U z.d (4^(l.length*(U.card+1))*((U.card+1:ℤ)*b)) := by
  induction l with
  | nil => simp [history]
  | cons x l ih =>
    intro z hz
    rw [List.toFinset_cons] at sub
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    have inc := (insert_subset_iff.mp sub).2
    let c : ℤ := 4^(l.length*(U.card+1))*((U.card+1:ℤ)*b)
    have le : b ≤ c := by
      have h : b ≤ (U.card+1:ℤ)*b := by rw [add_mul,one_mul]; nlinarith
      exact h.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    rw [List.length_cons,Nat.succ_mul,add_comm (l.length * _),pow_add,mul_assoc]
    rw [history,List.mem_append] at hz
    rcases hz with hz|hz
    · exact (ih hl inc z hz).mono (le_mul_of_one_le_left (hb.trans le) (one_le_pow₀ (by norm_num)))
    cases e : build w U l with
    | none => simp [e] at hz
    | some a =>
      have spec := build_spec (w := w) (U := U) hl inc
      rw [e] at spec
      have good : Good w R U l.toFinset a := spec
      rw [e] at hz
      have h := scans_bound (b := c) (fun i hi j hj => (price i hi j hj).trans le)
        sub (seed_inv good (x := x) (by simpa using hx)) (build_bound price hb hl inc e)
        (hb.trans le) (a.L.card+1) z hz
      exact h.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.succ_le_succ (card_le_card good.sub))) (hb.trans le))

end ATSPCore.Hungarian
