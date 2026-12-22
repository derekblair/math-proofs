import MathProofs.PolyspacePoset.Weighted

/-! Polynomial grids for the endpoint and bump distributions. The singleton
case uses a cut at zero, with all dependent labels after the core. -/

namespace PolyspacePoset

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {Q A B : Finset α} {w : List α} {k : ℕ}

theorem flat (f : Family Q A) (h : ∀ x ∈ w, x ∈ A) :
    bumps w = 0 ∧ token Q w.getLast? = none := by
  constructor
  · induction w with
    | nil => rfl
    | cons x w ih =>
      rw [bumps,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      cases w with
      | nil => rfl
      | cons y w =>
        simp [boundary,f.maximal x (h x (by simp)) y (.inr (h y (by simp)))]
  · cases e : w.getLast? with
    | none => rfl
    | some x => simp [token,f.apart x (h x (List.mem_of_getLast? e))]

def blank (A : Finset α) : Distribution α :=
  fun k g => falling A.card k * g (none,none,0)

theorem blank_scores (f : Family ∅ A) : scores ∅ A = blank A := by
  funext k g
  unfold scores blank falling
  rw [← countRow_emptyCore f]
  apply sum_const_nat
  intro w hw
  obtain ⟨h,e⟩ := flat f (w := w) fun x hx =>
    ((mem_words.mp hw).allowed x hx).resolve_left (notMem_empty _)
  have a : token ∅ w.head? = none := by cases w.head? <;> simp [token]
  simp only [summary,h,e,a]

def constrainedBins (Q B : Finset α) : Distribution α :=
  fun r g => falling B.card r * ∑ x ∈ Q,
    g (some x, if r = 0 then some x else none, if r = 0 then 0 else 1)

theorem forced_scores {x : α} (f : Family {x} B)
    (hb : ∀ b ∈ B, ∃ y ∈ ({x} : Finset α), y < b) :
    scores {x} B = constrainedBins {x} B := by
  funext r g
  unfold scores constrainedBins falling
  rw [sum_singleton,← constrained_count f hb]
  apply sum_const_nat
  intro w hw
  have h := mem_words.mp hw
  obtain ⟨z,hz,t,rfl⟩ := first_core (singleton_nonempty _) hb h
  have hzx := mem_singleton.mp hz
  subst z
  have al (a) (ha : a ∈ t) : a ∈ B :=
    (h.allowed a (List.mem_cons_of_mem _ ha)).resolve_left fun e =>
      ((good_cons.mp h.good).1 a ha).1 (mem_singleton.mp e).symm
  have sz := h.size
  simp only [List.length_cons,card_singleton] at sz
  cases t with
  | nil =>
    have : r = 0 := by simp only [List.length_nil] at sz; omega
    simp [summary,token,bumps,boundary,this]
  | cons a t =>
    have ne : r ≠ 0 := by simp only [List.length_cons] at sz; omega
    obtain ⟨y,hy,lt⟩ := hb a (al a List.mem_cons_self)
    rw [mem_singleton.mp hy] at lt
    obtain ⟨b,l⟩ := flat f al
    have first : token {x} (some x) = some x := by simp [token]
    simp only [summary,List.head?_cons,first,List.getLast?_cons_cons,l,bumps.eq_2 x (a :: t),
      b,boundary,ite_eq_left lt,ite_eq_right ne,Nat.add_zero]

def singleBins (Q A : Finset α) : Distribution α :=
  let E := early Q A
  splitScore ∅ Q E.card (blank E) (constrainedBins Q (A \ E))

theorem single_scores (f : Family Q A) (hq : Q.card = 1) : scores Q A = singleBins Q A := by
  have iz : ideals Q 0 = {∅} := by
    ext L
    rw [mem_ideals, mem_singleton]
    exact ⟨fun h => card_eq_zero.mp h.size,
      fun e => e.symm ▸ ⟨empty_subset _,card_empty,by simp⟩⟩
  funext k g
  rw [scores_split f (d := 0) (by omega), iz, sum_singleton]
  simp only [sdiff_empty,singleBins]
  obtain ⟨x,rfl⟩ := card_eq_one.mp hq
  rw [blank_scores (f.restrict (empty_subset _) (early_sub {x} A)),
    forced_scores (f.restrict (Subset.refl _) sdiff_subset) (late_pred {x} A)]

abbrev Grid (α : Type*) := Multiset ((ℕ × Key α) × ℕ)

def domain (Q A : Finset α) := range (A.card+1) ×ˢ keys Q (Q.card + A.card)

def hit {β : Type*} [DecidableEq β] (u v : β) : ℕ := if v = u then 1 else 0

def contribution (n : ℕ) (g : Key α → ℕ) (u : Key α) : ℕ :=
  if n = 0 then 0 else n * g u

omit [DecidableEq α] [PartialOrder α] [DecidableLT α] in
theorem contribution_eq (n : ℕ) (g : Key α → ℕ) (u : Key α) :
    contribution n g u = n * g u := by by_cases h : n = 0 <;> simp [contribution,h]

def readBins (Q A : Finset α) (t : Grid α) : Distribution α :=
  fun k g => if k ≤ A.card then
    ∑ u ∈ keys Q (Q.card+k), contribution (lookup t (k,u)) g u else 0

def Correct (Q A : Finset α) (t : Grid α) : Prop :=
  ∀ p ∈ domain Q A, lookup t p = scores Q A p.1 (hit p.2)

omit [DecidableLT α] [PartialOrder α] in
theorem in_domain {u : Key α} (hk : k ≤ A.card) (hu : u ∈ keys Q (Q.card+k)) :
    (k,u) ∈ domain Q A := by
  simp only [domain,keys,mem_product,mem_range] at hu ⊢
  exact ⟨by omega, hu.1,hu.2.1,by omega⟩

theorem read_correct {t : Grid α} (ht : Correct Q A t) : readBins Q A t = scores Q A := by
  funext k g
  by_cases hk : k ≤ A.card
  · rw [readBins,ite_eq_left hk]

    trans ∑ u ∈ keys Q (Q.card+k), scores Q A k (hit u) * g u
    · exact sum_congr rfl fun u hu => by rw [contribution_eq,ht _ (in_domain hk hu)]
    simp only [scores,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w hw => ?_
    have mem := summary_mem Q w
    rw [(mem_words.mp hw).size] at mem
    simp [hit,mem]
  · have e : words Q A k = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ hw => hk (mem_words.mp hw).bound
    simp [readBins,hk,scores,e]

def tabulate (Q A : Finset α) (f : Distribution α) : Grid α :=
  cache (domain Q A) fun p => f p.1 (hit p.2)

theorem tabulate_correct {f : Distribution α} (he : scores Q A = f) :
    Correct Q A (tabulate Q A f) := by
  intro p hp
  rw [tabulate,cache_hit hp,he]

def binRules : Rules α where
  State _ := Grid α
  emptyCore Q A := tabulate Q A (blank A)
  oneCore Q A := tabulate Q A (singleBins Q A)
  start Q A := cache (domain Q A) fun _ => 0
  join Q A L left right acc :=
    let R := Q \ L
    let E := early R A
    cache (domain Q A) fun p => lookup acc p +
      splitScore L R E.card (readBins L E left) (readBins R (A \ E) right) p.1 (hit p.2)

variable {xs : List α}

theorem walk_bins (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A)
    {fuel : ℕ} (hf : Q.card ≤ fuel) : Correct Q A (walk binRules xs fuel Q A) := by
  induction fuel generalizing Q A with
  | zero =>
    obtain rfl := card_eq_zero.mp (show Q.card = 0 by omega)
    rw [walk]
    exact tabulate_correct (blank_scores f)
  | succ fuel ih =>
    rw [walk]
    split
    next h =>
      obtain rfl := card_eq_zero.mp h
      exact tabulate_correct (blank_scores f)
    next h0 =>
      split
      next h1 => exact tabulate_correct (single_scores f h1)
      next h1 =>
        intro p hp
        have hd : Q.card / 2 < Q.card := by omega
        rw [scores_split f hd]
        let price := fun L : Finset α =>
          let R := Q \ L
          let E := early R A
          splitScore L R E.card (scores L E) (scores R (A \ E)) p.1 (hit p.2)
        have inc (L) (hl : Ideal Q L (Q.card / 2)) (b : Grid α) :
            lookup (binRules.step (walk binRules xs fuel) Q A L b) p = lookup b p + price L := by
          have size := hl.size
          have balance := hl.balance
          have left := read_correct (ih (hl.sub.trans hq) (left_family f hl.sub) (by omega))
          have right := read_correct (ih (sdiff_subset.trans hq) (right_family f L) (by omega))
          dsimp only [Rules.step,binRules] at left right ⊢
          rw [cache_hit hp,left,right]
        have eq := sweep_sum hn hq _ (fun b : Grid α => lookup b p) price inc
          (cache (domain Q A) (fun _ => 0))
        rw [cache_hit hp,Nat.zero_add] at eq
        exact eq

def bins (xs : List α) (Q A : Finset α) : Distribution α :=
  let t := walk binRules xs Q.card Q A
  readBins Q A t

theorem bins_correct (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A) :
    bins xs Q A = scores Q A :=
  read_correct (walk_bins hn hq f (le_refl _))

end PolyspacePoset
