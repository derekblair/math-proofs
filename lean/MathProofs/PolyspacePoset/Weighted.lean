import MathProofs.PolyspacePoset.Slots

/-! The weighted midpoint recurrence. Scoring by an arbitrary function makes
both indicator bins and endpoint joins instances of the same proof. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {Q A R L B T : Finset α} {p s : List α} {i r j d : ℕ}

abbrev Distribution (α : Type*) := ℕ → (Key α → ℕ) → ℕ

noncomputable def scores (Q A : Finset α) : Distribution α :=
  fun k g => ∑ w ∈ words Q A k, g (summary Q w)

def glue (l : ℕ) (u v : Key α) : Key α :=
  (if l = 0 then v.1 else u.1, v.2.1, u.2.2 + v.2.2 + boundary u.2.1 v.1)

omit [DecidableLT α] in
theorem local_token (f : Family Q A) (hr : R ⊆ Q) {x : Option α}
    (hx : ∀ a, x = some a → a ∈ R ∨ a ∈ A) : token Q x = token R x := by
  cases x with
  | none => rfl
  | some a =>
    by_cases h : a ∈ R
    · simp [token,h,hr h]
    · simp [token,h,f.apart a ((hx a rfl).resolve_left h)]

theorem optional_boundary (f : Family Q A) {x : Option α}
    (hx : ∀ a, x = some a → a ∈ Q ∨ a ∈ A) {z : α} (hz : z ∈ Q ∨ z ∈ A) :
    boundary x (some z) = boundary (token Q x) (some z) := by
  cases x with
  | none => rfl
  | some a =>
    by_cases h : a ∈ Q
    · simp [token,h]
    · simp [token,h,boundary,f.maximal a ((hx a rfl).resolve_left h) z hz]

theorem summary_glue (f : Family Q A) (hl : L ⊆ Q)
    (hp : Row L (early (Q \ L) A) i p) (ht : T ⊆ early (Q \ L) A)
    (hs : TailRow (Q \ L) (A \ early (Q \ L) A) r T s) :
    summary Q (p ++ s) = glue (L.card+i) (summary L p) (summary (Q \ L) s) := by
  let R := Q \ L
  have pl (x) (hx : x ∈ p) : x ∈ L ∨ x ∈ A :=
    (hp.allowed x hx).imp id (fun h => early_sub R A h)
  have sr (x) (hx : x ∈ s) : x ∈ R ∨ x ∈ A :=
    (hs.row.allowed x hx).imp id (fun h => (mem_union.mp h).elim
      (fun u => (mem_sdiff.mp u).1) (fun u => early_sub R A (ht u)))
  have first := local_token f hl (x := p.head?) (fun _ h => pl _ (List.mem_of_head? h))
  have last := local_token f (R := R) sdiff_subset (x := s.getLast?)
    (fun _ h => sr _ (List.mem_of_getLast? h))
  have meet (z) (hz : z ∈ R) : boundary p.getLast? (some z) =
      boundary (token L p.getLast?) (some z) := by
    have a (x) (e : p.getLast? = some x) := pl x (List.mem_of_getLast? e)
    rw [← local_token f hl a]
    exact optional_boundary f (fun x e => (a x e).imp (fun h => hl h) id)
      (.inl (mem_sdiff.mp hz).1)
  obtain ⟨z,hz,t,rfl⟩ := hs.first
  have zz : token R (some z) = some z := by simp [token,show z ∈ R from hz]
  have hlast : ((z :: t).getLast?).or p.getLast? = (z :: t).getLast? := by
    rw [List.getLast?_cons]; rfl
  change summary Q (p ++ z :: t) = glue (L.card+i) (summary L p) (summary R (z :: t))
  simp only [summary,glue,bumps_append, List.head?_append,List.head?_cons,List.getLast?_append,
    hlast, last,zz,meet z hz,← hp.size]
  cases p with
  | nil => simp [token,(mem_sdiff.mp hz).1]
  | cons => simpa using first

def splitScore (L R : Finset α) (e : ℕ) (left right : Distribution α) : Distribution α :=
  fun k g => ∑ i ∈ range (k+1), ∑ r ∈ range (k-i+1),
    left i fun u => (e-i).choose (k-i-r) *
      right r (pull R (R.card+r) (k-i-r) fun v => g (glue (L.card+i) u v))

theorem fibre_score (f : Family Q A) (hl : Ideal Q L d) (hd : d < Q.card)
    (i r j : ℕ) (g : Key α → ℕ) :
    let R := Q \ L
    let E := early R A
    ∑ p ∈ words L E i, ∑ T ∈ (E \ p.toFinset).powersetCard j,
      ∑ s ∈ tails R (A \ E) r T, g (summary Q (p ++ s)) =
    scores L E i (fun u => (E.card-i).choose j *
      scores R (A \ E) r (pull R (R.card+r) j fun v => g (glue (L.card+i) u v))) := by
  intro R E
  refine sum_congr rfl fun p hp => ?_
  have hu := (mem_words.mp hp).card_unused (left_family f hl.sub)
  rw [← hu, ← card_powersetCard]
  apply sum_const_nat
  intro T ht
  obtain ⟨sub,hj⟩ := mem_powersetCard.mp ht
  have ts : T ⊆ E := fun _ hx => (mem_sdiff.mp (sub hx)).1
  have free := extras_free f (R := R) sdiff_subset ts
  rw [← hj,scores,← tails_score (hl.rest hd) (late_pred R A) free]
  refine sum_congr rfl fun s hs => ?_
  rw [summary_glue f hl.sub (mem_words.mp hp) ts (mem_tails.mp hs)]

theorem scores_split (f : Family Q A) (hd : d < Q.card) (k : ℕ) (g : Key α → ℕ) :
    scores Q A k g = ∑ L ∈ ideals Q d,
      let R := Q \ L
      let E := early R A
      splitScore L R E.card (scores L E) (scores R (A \ E)) k g := by
  trans ∑ c ∈ packets Q A d k, g (summary Q (decode c))
  · symm
    exact sum_bij (fun c _ => decode c) (fun _ h => decode_mem f h)
      (fun _ h _ h' e => decode_inj f h h' e)
      (fun _ hw => by obtain ⟨c,h,e⟩ := decode_surj f hd hw; exact ⟨c,h,e⟩) (fun _ _ => rfl)
  simp only [packets,sum_sigma,decode,splitScore]
  refine sum_congr rfl fun L hL => sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  exact fibre_score f (mem_ideals.mp hL) hd i r (k-i-r) g

end PolyspacePoset
