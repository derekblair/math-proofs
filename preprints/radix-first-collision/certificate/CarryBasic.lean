import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Carry25

def val (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + q * val q xs

def trace (q : ℤ) (d : ℤ) : List ℤ → ℤ → Prop
  | [], e => d = e
  | x :: xs, e => ∃ z, d = x + q * z ∧ trace q z xs e

theorem trace_iff (q d e : ℤ) (xs : List ℤ) :
    trace q d xs e ↔ d = val q xs + q ^ xs.length * e := by
  induction xs generalizing d with
  | nil => simp [trace, val]
  | cons x xs ih =>
    simp only [trace, val, List.length_cons, ih, pow_succ]
    constructor
    · rintro ⟨z, hd, hz⟩
      rw [hd, hz]
      ring
    · intro h
      refine ⟨val q xs + q ^ xs.length * e, ?_, rfl⟩
      rw [h]
      ring

def delta (A : Finset ℤ) (x : ℤ) : Prop := ∃ a ∈ A, ∃ b ∈ A, x = b-a

def walk (q : ℤ) (A : Finset ℤ) (d : ℤ) : List ℤ → ℤ → Prop
  | [], e => d = e
  | x :: xs, e => delta A (d-q*x) ∧ walk q A x xs e

def diffs (q : ℤ) (d : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (d-q*x) :: diffs q x xs

theorem diffs_length (q d : ℤ) (xs : List ℤ) : (diffs q d xs).length = xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [diffs, ih]

theorem walk_iff (q : ℤ) (hq : q ≠ 0) (A : Finset ℤ) (d e : ℤ) (xs : List ℤ) :
    walk q A d xs e ↔ trace q d (diffs q d xs) e ∧
      (∀ t ∈ diffs q d xs, delta A t) := by
  induction xs generalizing d with
  | nil => simp [walk, diffs, trace]
  | cons x xs ih =>
    constructor
    · intro hw
      obtain ⟨hx,hw⟩ := hw
      obtain ⟨ht,hm⟩ := (ih x).mp hw
      refine ⟨⟨x, by ring, ht⟩, ?_⟩
      intro t h
      simp only [diffs, List.mem_cons] at h
      rcases h with rfl | h
      · exact hx
      · exact hm t h
    · rintro ⟨⟨z,hz,ht⟩,hm⟩
      have hmul : q*x = q*z := by linarith only [hz]
      have he : x = z := mul_left_cancel₀ hq hmul
      subst z
      refine ⟨hm _ (by simp [diffs]), (ih x).mpr ⟨ht, ?_⟩⟩
      intro t h
      exact hm t (by simp [diffs, h])

#print axioms trace_iff
#print axioms diffs_length
#print axioms walk_iff

theorem delta_bounds {A : Finset ℤ} {D t : ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D) (h : delta A t) : -D ≤ t ∧ t ≤ D := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨ha0,haD⟩ := hA a ha
  obtain ⟨hb0,hbD⟩ := hA b hb
  omega

theorem delta_neg {A : Finset ℤ} {t : ℤ} (h : delta A t) : delta A (-t) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact ⟨b,hb,a,ha,by ring⟩

theorem step_strict {q D d x : ℤ} (hq : 2 ≤ q) (_hD : 0 < D)
    (hd : -D < (q-1)*d ∧ (q-1)*d < D)
    (hx : -D ≤ d-q*x ∧ d-q*x ≤ D) :
    -D < (q-1)*x ∧ (q-1)*x < D := by
  have hq0 : 0 < q := by omega
  have hqm : 0 < q-1 := by omega
  have hu := mul_le_mul_of_nonneg_left hx.1 hqm.le
  have hl := mul_le_mul_of_nonneg_left hx.2 hqm.le
  constructor
  · by_contra! hh
    have hc := mul_le_mul_of_nonneg_left hh hq0.le
    nlinarith only [hl, hd.1, hc]
  · by_contra! hh
    have hc := mul_le_mul_of_nonneg_left hh hq0.le
    nlinarith only [hu, hd.2, hc]

theorem walk_strict {q D : ℤ} (A : Finset ℤ) (hq : 2 ≤ q) (hD : 0 < D)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D) (xs : List ℤ) (d e : ℤ)
    (hd : -D < (q-1)*d ∧ (q-1)*d < D) (hw : walk q A d xs e) :
    ∀ x ∈ xs, -D < (q-1)*x ∧ (q-1)*x < D := by
  induction xs generalizing d with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := hw
    have hs := step_strict hq hD hd (delta_bounds hA hx)
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hs
    · exact ih x hs ht y hy

theorem walk_neg {q : ℤ} (A : Finset ℤ) (xs : List ℤ) (d e : ℤ)
    (hw : walk q A d xs e) : walk q A (-d) (xs.map Neg.neg) (-e) := by
  induction xs generalizing d with
  | nil => simpa [walk] using hw
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := hw
    refine ⟨?_, ih x ht⟩
    have hn := delta_neg hx
    convert hn using 1 ; ring

#print axioms delta_bounds
#print axioms step_strict
#print axioms walk_strict
#print axioms walk_neg


theorem walk_append (q : ℤ) (A : Finset ℤ) (xs ys : List ℤ) (d e : ℤ) :
    walk q A d (xs ++ ys) e ↔ ∃ z, walk q A d xs z ∧ walk q A z ys e := by
  induction xs generalizing d with
  | nil =>
    constructor
    · intro h
      exact ⟨d,rfl,h⟩
    · rintro ⟨z,hd,hz⟩
      change d = z at hd
      simpa [hd] using hz
  | cons x xs ih =>
    simp only [List.cons_append, walk]
    constructor
    · rintro ⟨h,hw⟩
      obtain ⟨z,h1,h2⟩ := (ih x).mp hw
      exact ⟨z,⟨h,h1⟩,h2⟩
    · rintro ⟨z,⟨h,h1⟩,h2⟩
      exact ⟨h,(ih x).mpr ⟨z,h1,h2⟩⟩

theorem walk_singleton (q : ℤ) (A : Finset ℤ) (d e x : ℤ) :
    walk q A d [x] e ↔ delta A (d-q*x) ∧ x=e := Iff.rfl

theorem walk_split_vertex (q : ℤ) (A : Finset ℤ) (xs ys : List ℤ) (d x e : ℤ) :
    walk q A d (xs ++ x :: ys) e ↔
      walk q A d (xs ++ [x]) x ∧ walk q A x ys e := by
  have heq : xs ++ x :: ys = (xs ++ [x]) ++ ys := by simp
  rw [heq, walk_append]
  constructor
  · rintro ⟨z,h1,h2⟩
    have hs := (walk_append q A xs [x] d z).mp h1
    obtain ⟨w,_,hw⟩ := hs
    have hz := ((walk_singleton q A w z x).mp hw).2
    subst z
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨x,h1,h2⟩

#print axioms walk_append
#print axioms walk_split_vertex

theorem trace_to_walk (q : ℤ) (A : Finset ℤ) (d e : ℤ) (ts : List ℤ)
    (ht : trace q d ts e) (hm : ∀ t ∈ ts, delta A t) :
    ∃ xs, walk q A d xs e ∧ diffs q d xs = ts := by
  induction ts generalizing d with
  | nil => exact ⟨[],ht,rfl⟩
  | cons t ts ih =>
    obtain ⟨x,hx,hr⟩ := ht
    obtain ⟨xs,hw,he⟩ := ih x hr (fun u hu => hm u (by simp [hu]))
    have hd : d-q*x=t := by linarith only [hx]
    exact ⟨x::xs,⟨by simpa [hd] using hm t (by simp),hw⟩,by simp [diffs,hd,he]⟩

theorem diffs_all_zero (q : ℤ) (xs : List ℤ)
    (h : ∀ x ∈ xs, x = 0) : ∀ t ∈ diffs q 0 xs, t = 0 := by
  induction xs with
  | nil => simp [diffs]
  | cons x xs ih =>
    have hx := h x (by simp)
    subst x
    simpa [diffs] using ih (fun x hx => h x (by simp [hx]))

theorem closed_walk_of_relation (q : ℤ) (A : Finset ℤ) (ts : List ℤ)
    (hv : val q ts = 0) (hm : ∀ t ∈ ts, delta A t) (hn : ∃ t ∈ ts, t ≠ 0) :
    ∃ xs, xs.length = ts.length ∧ walk q A 0 xs 0 ∧ ∃ x ∈ xs, x ≠ 0 := by
  have ht := (trace_iff q 0 0 ts).mpr (by simp [hv])
  obtain ⟨xs,hw,he⟩ := trace_to_walk q A 0 0 ts ht hm
  refine ⟨xs,by rw [← he,diffs_length],hw,?_⟩
  by_contra! hh
  obtain ⟨t,ht,ht0⟩ := hn
  exact ht0 (diffs_all_zero q xs hh t (he ▸ ht))

#print axioms trace_to_walk
#print axioms closed_walk_of_relation

def bad (q : ℤ) (A : Finset ℤ) (xs : List ℤ) : Prop :=
  walk q A 0 xs 0 ∧ ∃ x ∈ xs, x ≠ 0

theorem bad_last_zero (q : ℤ) (A : Finset ℤ) (xs : List ℤ) (hx : bad q A xs) :
    ∃ ys, xs = ys ++ [0] := by
  obtain h | ⟨ys,a,h⟩ := List.eq_nil_or_concat xs
  · subst xs
    simp [bad] at hx
  · have h' : xs = ys ++ [a] := by simpa using h
    rw [h'] at hx
    obtain ⟨z,_,hz⟩ := (walk_append q A ys [a] 0 0).mp hx.1
    have ha := ((walk_singleton q A z 0 a).mp hz).2
    subst a
    exact ⟨ys,h'⟩

theorem pairwise_from_decomp {α : Type} (R : α → α → Prop) (xs : List α)
    (h : ∀ p m s a b, xs = p ++ a :: m ++ b :: s → R a b) :
    xs.Pairwise R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro b hb
      obtain ⟨p,s,hp⟩ := List.mem_iff_append.mp hb
      exact h [] p s a b (by simp [hp])
    · apply ih
      intro p m s b c hc
      exact h (a::p) m s b c (by simp [hc])

theorem shortest_no_inner_zero (q : ℤ) (A : Finset ℤ) (ys : List ℤ)
    (hb : bad q A (ys ++ [0]))
    (hmin : ∀ zs, bad q A zs → (ys ++ [0]).length ≤ zs.length) :
    ∀ x ∈ ys, x ≠ 0 := by
  intro x hx he
  subst x
  obtain ⟨p,s,hs⟩ := List.mem_iff_append.mp hx
  have hy : ys ++ [0] = p ++ 0 :: (s ++ [0]) := by simp [hs,List.append_assoc]
  have ⟨hp,ht⟩ := (walk_split_vertex q A p (s++[0]) 0 0 0).mp (hy ▸ hb.1)
  obtain ⟨u,hu,hu0⟩ := hb.2
  rw [hy] at hu
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with hu | hu | hu | hu
  · have hb' : bad q A (p++[0]) := ⟨hp,⟨u,by simp [hu],hu0⟩⟩
    have h := hmin _ hb'
    simp [hs] at h
  · exact hu0 hu
  · have hb' : bad q A (s++[0]) := ⟨ht,⟨u,by simp [hu],hu0⟩⟩
    have h := hmin _ hb'
    simp [hs] at h
    omega
  · exact hu0 hu

theorem shortest_abs_nodup (q : ℤ) (A : Finset ℤ) (ys : List ℤ)
    (hb : bad q A (ys ++ [0]))
    (hmin : ∀ zs, bad q A zs → (ys ++ [0]).length ≤ zs.length) :
    (ys.map Int.natAbs).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply pairwise_from_decomp
  intro p m s a b he hab
  have ha : a ≠ 0 := shortest_no_inner_zero q A ys hb hmin a (by simp [he])
  have hy : ys ++ [0] = p ++ a :: (m ++ b :: (s ++ [0])) := by
    simp [he,List.append_assoc]
  obtain ⟨hp,ht⟩ := (walk_split_vertex q A p (m ++ b :: (s++[0])) 0 a 0).mp (hy ▸ hb.1)
  obtain ⟨_,hs⟩ := (walk_split_vertex q A m (s++[0]) a b 0).mp ht
  rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
  · have hs' : walk q A a (s++[0]) 0 := by simpa [h] using hs
    have hcut := (walk_append q A (p++[a]) (s++[0]) 0 0).mpr ⟨a,hp,hs'⟩
    have hlen := hmin _ ⟨hcut,⟨a,by simp,ha⟩⟩
    simp [he] at hlen
    omega
  · have hs' : walk q A a ((s++[0]).map Neg.neg) 0 := by
      simpa [h] using walk_neg A (s++[0]) b 0 hs
    have hcut := (walk_append q A (p++[a]) ((s++[0]).map Neg.neg) 0 0).mpr ⟨a,hp,hs'⟩
    have hlen := hmin _ ⟨hcut,⟨a,by simp,ha⟩⟩
    simp [he] at hlen
    omega

#print axioms shortest_no_inner_zero
#print axioms shortest_abs_nodup

theorem walk_smallest (q D : ℤ) (A : Finset ℤ)
    (hq : 2 ≤ q) (hD : 0 < D) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D)
    (hb : ∃ xs, bad q A xs) :
    ∃ xs, bad q A xs ∧ xs.length ≤ ((D-1)/(q-1)).toNat + 1 := by
  classical
  let P : ℕ → Prop := fun n => ∃ xs, xs.length = n ∧ bad q A xs
  have hex : ∃ n, P n := by
    obtain ⟨xs,hxs⟩ := hb
    exact ⟨xs.length,xs,rfl,hxs⟩
  obtain ⟨xs,hlen,hxs⟩ := Nat.find_spec hex
  have hmin : ∀ zs, bad q A zs → xs.length ≤ zs.length := by
    intro zs hz
    rw [hlen]
    exact Nat.find_min' hex ⟨zs,rfl,hz⟩
  obtain ⟨ys,rfl⟩ := bad_last_zero q A xs hxs
  refine ⟨ys++[0],hxs,?_⟩
  let B := ((D-1)/(q-1)).toNat
  have hq1 : 0 < q-1 := by omega
  have hfloor : 0 ≤ (D-1)/(q-1) := Int.ediv_nonneg (by omega) hq1.le
  have hB : (B : ℤ) = (D-1)/(q-1) := Int.toNat_of_nonneg hfloor
  have hs := walk_strict A hq hD hA (ys++[0]) 0 0 (by simp; omega) hxs.1
  have hn := shortest_abs_nodup q A ys hxs hmin
  have hsubset : (ys.map Int.natAbs).toFinset ⊆ (Finset.range (B+1)).erase 0 := by
    intro j hj
    simp only [List.mem_toFinset,List.mem_map] at hj
    obtain ⟨x,hx,rfl⟩ := hj
    obtain ⟨hl,hu⟩ := hs x (by simp [hx])
    have hx0 := shortest_no_inner_zero q A ys hxs hmin x hx
    have hmult : (x.natAbs : ℤ)*(q-1) ≤ D-1 := by
      rw [Int.natCast_natAbs,abs_eq_max_neg]
      rw [max_mul_of_nonneg _ _ hq1.le]
      simp only [max_le_iff]
      constructor <;> nlinarith only [hl,hu]
    have hcast : (x.natAbs : ℤ) ≤ (B : ℤ) := by
      rw [hB]
      exact (Int.le_ediv_iff_mul_le hq1).mpr hmult
    rw [Finset.mem_erase,Finset.mem_range]
    constructor
    · simpa using hx0
    · omega
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hn,List.length_map,Finset.card_erase_of_mem
      (Finset.mem_range.mpr (by omega : 0 < B+1)),Finset.card_range] at hcard
  simp only [List.length_append,List.length_singleton]
  omega

#print axioms walk_smallest

theorem diffs_nonzero_of_bad {q : ℤ} (hq : q ≠ 0) (A : Finset ℤ) (xs : List ℤ)
    (hb : bad q A xs) : ∃ t ∈ diffs q 0 xs, t ≠ 0 := by
  have aux : ∀ (ys : List ℤ), (∀ t ∈ diffs q 0 ys, t=0) → ∀ x ∈ ys, x=0 := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      intro h
      have hx := h (0-q*x) (by simp [diffs])
      have hx' : x=0 := by
        have hz : q*x=0 := by linarith only [hx]
        exact (mul_eq_zero.mp hz).resolve_left hq
      subst x
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · exact ih (fun t ht => h t (by simp [diffs,ht])) y hy
  by_contra! h
  obtain ⟨x,hx,hx0⟩ := hb.2
  exact hx0 (aux xs h x hx)

def relationBad (q : ℤ) (A : Finset ℤ) (ts : List ℤ) : Prop :=
  val q ts=0 ∧ (∀ t ∈ ts, delta A t) ∧ ∃ t ∈ ts, t≠0

theorem relation_of_bad {q : ℤ} (hq : q ≠ 0) (A : Finset ℤ) (xs : List ℤ)
    (hb : bad q A xs) : relationBad q A (diffs q 0 xs) := by
  obtain ⟨ht,hm⟩ := (walk_iff q hq A 0 0 xs).mp hb.1
  have hv := (trace_iff q 0 0 (diffs q 0 xs)).mp ht
  exact ⟨by simpa using hv.symm,hm,diffs_nonzero_of_bad hq A xs hb⟩

def digits (A : Finset ℤ) (xs : List ℤ) : Prop := ∀ x ∈ xs, x ∈ A

def wordDiff (xs ys : List ℤ) : List ℤ := List.zipWith (fun a b => b-a) xs ys

theorem wordDiff_spec (q : ℤ) (A : Finset ℤ) (xs ys : List ℤ)
    (hlen : xs.length=ys.length) (hx : digits A xs) (hy : digits A ys) :
    (wordDiff xs ys).length=xs.length ∧
    val q (wordDiff xs ys)=val q ys-val q xs ∧
    (∀ t ∈ wordDiff xs ys, delta A t) ∧
    ((∀ t ∈ wordDiff xs ys, t=0) → xs=ys) := by
  induction xs generalizing ys with
  | nil =>
    have h : ys=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst ys
    simp [wordDiff,val]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : xs.length=ys.length := by simpa using hlen
      obtain ⟨hl,hv,hd,he⟩ := ih ys hlen' (fun u hu=>hx u (by simp [hu]))
        (fun u hu=>hy u (by simp [hu]))
      change ((b-a) :: wordDiff xs ys).length=(a::xs).length ∧
        val q ((b-a) :: wordDiff xs ys)=val q (b::ys)-val q (a::xs) ∧
        (∀ t ∈ (b-a) :: wordDiff xs ys, delta A t) ∧
        ((∀ t ∈ (b-a) :: wordDiff xs ys, t=0) → a::xs=b::ys)
      refine ⟨by simp [hl],?_,?_,?_⟩
      · simp only [val,hv]
        ring
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨a,hx a (by simp),b,hy b (by simp),rfl⟩
        · exact hd t ht
      · intro h
        have hab : b-a=0 := h (b-a) (by simp)
        have hab' : a=b := by omega
        have htail := he (fun t ht=>h t (by simp [ht]))
        simp [hab',htail]

theorem delta_lift (A : Finset ℤ) (ts : List ℤ) (hm : ∀ t ∈ ts, delta A t) :
    ∃ xs ys, xs.length=ts.length ∧ ys.length=ts.length ∧ digits A xs ∧
      digits A ys ∧ wordDiff xs ys=ts := by
  induction ts with
  | nil => exact ⟨[],[],rfl,rfl,by simp [digits],by simp [digits],rfl⟩
  | cons t ts ih =>
    obtain ⟨a,ha,b,hb,he⟩ := hm t (by simp)
    obtain ⟨xs,ys,hxl,hyl,hx,hy,hd⟩ := ih (fun t ht => hm t (by simp [ht]))
    refine ⟨a::xs,b::ys,by simp [hxl],by simp [hyl],?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      · exact hx u hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hb
      · exact hy u hu
    · change (b-a) :: wordDiff xs ys = t :: ts
      rw [← he,hd]

theorem wordDiff_self (xs : List ℤ) : ∀ t ∈ wordDiff xs xs, t=0 := by
  induction xs with
  | nil => simp [wordDiff]
  | cons a xs ih => simp [wordDiff] at *

def collision (q : ℤ) (A : Finset ℤ) (k : ℕ) : Prop :=
    ∃ xs ys, xs.length=k ∧ ys.length=k ∧ digits A xs ∧ digits A ys ∧
      val q xs=val q ys ∧ xs≠ys

theorem collision_iff_relation (q : ℤ) (A : Finset ℤ) (k : ℕ) :
    collision q A k ↔ ∃ ts, ts.length=k ∧ relationBad q A ts := by
  constructor
  · rintro ⟨xs,ys,hxl,hyl,hx,hy,hv,hne⟩
    obtain ⟨hl,hd,hm,he⟩ := wordDiff_spec q A xs ys (hxl.trans hyl.symm) hx hy
    refine ⟨wordDiff xs ys, hl.trans hxl,by simp [hd,hv],hm,?_⟩
    by_contra! h
    exact hne (he h)
  · rintro ⟨ts,hl,hv,hm,hn⟩
    obtain ⟨xs,ys,hxl,hyl,hx,hy,he⟩ := delta_lift A ts hm
    obtain ⟨_,hd,_,_⟩ := wordDiff_spec q A xs ys (hxl.trans hyl.symm) hx hy
    rw [he,hv] at hd
    refine ⟨xs,ys,hxl.trans hl,hyl.trans hl,hx,hy,by omega,?_⟩
    intro h
    subst ys
    obtain ⟨t,ht,ht0⟩ := hn
    exact ht0 (wordDiff_self xs t (he ▸ ht))

theorem collision_iff_closed_walk {q : ℤ} (hq : q≠0) (A : Finset ℤ) (k : ℕ) :
    collision q A k ↔ ∃ xs, xs.length=k ∧ bad q A xs := by
  rw [collision_iff_relation]
  constructor
  · rintro ⟨ts,hl,hv,hm,hn⟩
    obtain ⟨xs,hxl,hw,hne⟩ := closed_walk_of_relation q A ts hv hm hn
    exact ⟨xs,hxl.trans hl,hw,hne⟩
  · rintro ⟨xs,hl,hb⟩
    exact ⟨diffs q 0 xs,by rw [diffs_length,hl],relation_of_bad hq A xs hb⟩

theorem first_collision_bound (q D : ℤ) (A : Finset ℤ) (hq : 2 ≤ q)
    (hD : 0 < D) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D)
    (h : ∃ k, collision q A k) :
    ∃ k ≤ ((D-1)/(q-1)).toNat+1, collision q A k := by
  have hq0 : q≠0 := by omega
  obtain ⟨k,hk⟩ := h
  obtain ⟨xs,_,hxs⟩ := (collision_iff_closed_walk hq0 A k).mp hk
  obtain ⟨ys,hy,hlen⟩ := walk_smallest q D A hq hD hA ⟨xs,hxs⟩
  exact ⟨ys.length,hlen,(collision_iff_closed_walk hq0 A ys.length).mpr ⟨ys,rfl,hy⟩⟩

#print axioms collision_iff_relation
#print axioms collision_iff_closed_walk
#print axioms first_collision_bound

theorem collision_nonempty {q : ℤ} {A : Finset ℤ} {k : ℕ} (h : collision q A k) :
    ∃ a, a ∈ A := by
  obtain ⟨xs,ys,hxl,hyl,hx,_,_,hne⟩ := h
  cases xs with
  | nil =>
    have hz : k=0 := by simpa using hxl.symm
    have hy : ys=[] := List.length_eq_zero_iff.mp (hyl.trans hz)
    exact (hne hy.symm).elim
  | cons a xs => exact ⟨a,hx a (by simp)⟩

theorem collision_succ {q : ℤ} {A : Finset ℤ} {k : ℕ} (h : collision q A k) :
    collision q A (k+1) := by
  obtain ⟨a,ha⟩ := collision_nonempty h
  obtain ⟨xs,ys,hxl,hyl,hx,hy,hv,hne⟩ := h
  refine ⟨a::xs,a::ys,by simp [hxl],by simp [hyl],?_,?_,by simp [val,hv],by simpa⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ha
    · exact hx u hu
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ha
    · exact hy u hu

theorem collision_mono {q : ℤ} {A : Finset ℤ} {k l : ℕ} (h : k ≤ l)
    (hc : collision q A k) : collision q A l := by
  induction h with
  | refl => exact hc
  | step _ ih => exact collision_succ ih

theorem finite_test (q D : ℤ) (A : Finset ℤ) (hq : 2 ≤ q)
    (hD : 0 < D) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D) :
    (∀ k, ¬ collision q A k) ↔ ¬ collision q A (((D-1)/(q-1)).toNat+1) := by
  constructor
  · intro h; exact h _
  · intro h k hk
    obtain ⟨l,hl,hc⟩ := first_collision_bound q D A hq hD hA ⟨k,hk⟩
    exact h (collision_mono hl hc)

#print axioms collision_succ
#print axioms finite_test
end Carry25
