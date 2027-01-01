import MathProofs.HasseJump.BagClockJoint

/-! # A length bound for reduced load words

Split a word at a minimum. The entries strictly on each side are
distinct. Reflect the values on the right in the global value interval.
The resulting two sets cannot share either endpoint of that interval.
-/

namespace HasseJump.Frontier.Profile
open Finset

/-- Only the first n entries are used. The second rule forbids deleting
the interior of a segment whose endpoints enclose its values. -/
structure Reduced (f : ℕ → ℕ) (n : ℕ) : Prop where
  adjacent : ∀ i, i+1 < n → f i ≠ f (i+1)
  span : ∀ i j, i+1 < j → j < n →
    (∀ t, i ≤ t → t ≤ j →
      (f i ≤ f t ∧ f t ≤ f j) ∨ (f j ≤ f t ∧ f t ≤ f i)) → False

namespace Reduced

variable {f : ℕ → ℕ} {n m K : ℕ}

theorem rev (h : Reduced f n) : Reduced (fun i => f (n-1-i)) n := by
  constructor
  · intro i hi eq
    have ne := h.adjacent (n-1-(i+1)) (by omega)
    rw [show n-1-(i+1)+1 = n-1-i by omega] at ne
    exact ne eq.symm
  · intro i j far hj cover
    refine h.span (n-1-j) (n-1-i) (by omega) (by omega) ?_
    intro t ht tu
    have ht' := cover (n-1-t) (by omega) (by omega)
    change (f (n-1-i) ≤ f (n-1-(n-1-t)) ∧ f (n-1-(n-1-t)) ≤ f (n-1-j)) ∨
      (f (n-1-j) ≤ f (n-1-(n-1-t)) ∧ f (n-1-(n-1-t)) ≤ f (n-1-i)) at ht'
    rw [show n-1-(n-1-t) = t by omega] at ht'
    exact Or.symm ht'

/-- If a prefix ends in a minimum or maximum, the preceding entry
is a strict record in the opposite direction. -/
private theorem before_low (h : Reduced f n) (hm : m+1 < n)
    (low : ∀ i < m+1, f (m+1) ≤ f i) : ∀ i < m, f i < f m := by
  have ne : (range (m+1)).Nonempty := ⟨m,mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,top⟩ := exists_max_image _ f ne
  have near (x) (hx : x < m+1) (mx : f a ≤ f x) : x = m := by
    by_contra bad
    refine h.span x (m+1) (by omega) hm ?_
    intro t _ ht
    right
    by_cases e : t = m+1
    · subst t
      exact ⟨le_rfl,low x hx⟩
    exact ⟨low t (by omega),(top t (mem_range.mpr (by omega))).trans mx⟩
  have eq := near a (mem_range.mp ha) le_rfl
  intro i hi
  exact lt_of_not_ge fun le => hi.ne (near i (by omega) (by rw [eq]; exact le))

private theorem before_high (h : Reduced f n) (hm : m+1 < n)
    (high : ∀ i < m+1, f i ≤ f (m+1)) : ∀ i < m, f m < f i := by
  have ne : (range (m+1)).Nonempty := ⟨m,mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,bot⟩ := exists_min_image _ f ne
  have near (x) (hx : x < m+1) (mx : f x ≤ f a) : x = m := by
    by_contra bad
    refine h.span x (m+1) (by omega) hm ?_
    intro t _ ht
    left
    by_cases e : t = m+1
    · subst t
      exact ⟨high x hx,le_rfl⟩
    exact ⟨mx.trans (bot t (mem_range.mpr (by omega))),high t (by omega)⟩
  have eq := near a (mem_range.mp ha) le_rfl
  intro i hi
  exact lt_of_not_ge fun le => hi.ne (near i (by omega) (by rw [eq]; exact le))

theorem left_inj (h : Reduced f n) (hm : m < n)
    (extreme : (∀ i < m, f m ≤ f i) ∨ (∀ i < m, f i ≤ f m)) :
    Set.InjOn f (range m : Set ℕ) := by
  induction m with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i (mem_range.mp hi))
  | succ m ih =>
    have prev : (∀ i < m, f i < f m) ∨ (∀ i < m, f m < f i) :=
      extreme.imp (before_low h hm) (before_high h hm)
    have recInj := ih (by omega) (prev.elim
      (fun top => .inr fun i hi => (top i hi).le)
      (fun bot => .inl fun i hi => (bot i hi).le))
    have diff (i) (hi : i < m) : f i ≠ f m :=
      prev.elim (fun top => (top i hi).ne) (fun bot => (bot i hi).ne')
    intro i hi j hj eq
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    by_cases a : i = m
    · by_contra bad
      exact diff j (by omega) (eq.symm.trans (congrArg f a))
    by_cases b : j = m
    · exact False.elim (diff i (by omega) (eq.trans (congrArg f b)))
    exact @recInj i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) eq

/-- At most two entries per unit of the value range, plus one. -/
theorem length_le (h : Reduced f n) (bound : ∀ i < n, f i ≤ K) :
    n ≤ 2*K+1 := by
  by_cases short : n ≤ 1
  · omega
  have ne : (range n).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨m,hm,bot⟩ := exists_min_image _ f ne
  obtain ⟨p,hp,top⟩ := exists_max_image _ f ne
  have mn := mem_range.mp hm
  have pn := mem_range.mp hp
  have limits (i) (hi : i < n) : f m ≤ f i ∧ f i ≤ f p :=
    ⟨bot i (mem_range.mpr hi),top i (mem_range.mpr hi)⟩
  have gap : f m < f p := by
    have one : f 0 ≠ f 1 := h.adjacent 0 (by omega)
    have a := limits 0 (by omega)
    have b := limits 1 (by omega)
    omega
  let r := n-1-m
  let g := fun i => f m + f p - f (n-1-i)
  have injL := h.left_inj mn (.inl fun i hi => (limits i (by omega)).1)
  have injR : Set.InjOn g (range r : Set ℕ) := by
    have rinj := h.rev.left_inj (m := r) (by dsimp [r]; omega) (.inl (by
      intro i _
      change f (n-1-r) ≤ f (n-1-i)
      rw [show n-1-r = m by dsimp [r]; omega]
      exact (limits _ (by omega)).1))
    intro i hi j hj eq
    apply @rinj i hi j hj
    change f (n-1-i) = f (n-1-j)
    have a := limits (n-1-i) (by omega)
    have b := limits (n-1-j) (by omega)
    change f m + f p - f (n-1-i) = f m + f p - f (n-1-j) at eq
    omega
  let L := (range m).image f
  let R := (range r).image g
  have unionBound : L ∪ R ⊆ Ico (f m) (f p + 1) := by
    intro x hx
    apply mem_Ico.mpr
    rcases mem_union.mp hx with l | u
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      have li := mem_range.mp hi
      have a := limits i (by omega)
      omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    have a := limits (n-1-i) (by omega)
    dsimp only [g]
    omega
  have interBound : L ∩ R ⊆ Ico (f m + 1) (f p) := by
    intro x hx
    obtain ⟨l,u⟩ := mem_inter.mp hx
    obtain ⟨i,hi,e⟩ := mem_image.mp l
    obtain ⟨j,hj,d⟩ := mem_image.mp u
    have li := mem_range.mp hi
    have lj : j < n-1-m := mem_range.mp hj
    have a := limits i (by omega)
    have b := limits (n-1-j) (by omega)
    change f m + f p - f (n-1-j) = x at d
    apply mem_Ico.mpr
    by_contra bad
    refine h.span i (n-1-j) (by omega) (by omega) ?_
    intro t _ ht
    have c := limits t (by omega)
    omega
  have total := card_union_add_card_inter L R
  have u := card_le_card unionBound
  have i := card_le_card interBound
  rw [Nat.card_Ico] at u i
  have cl : L.card = m := by
    change ((range m).image f).card = m
    rw [card_image_of_injOn injL,card_range]
  have cr : R.card = n-1-m := by
    change ((range r).image g).card = r
    rw [card_image_of_injOn injR,card_range]
  have cap := bound p pn
  omega

variable {g : ℕ → ℕ} {p q : ℕ}

private theorem recover (h : Reduced f n) (e : Reduced g p)
    (hm : m < n) (hp : m < p)
    (extreme : ((∀ i < m, f m ≤ f i) ∧ (∀ i < m, g m ≤ g i)) ∨
      ((∀ i < m, f i ≤ f m) ∧ (∀ i < m, g i ≤ g m)))
    (sets : (range m).image f = (range m).image g) :
    ∀ i < m, f i = g i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    have prev : ((∀ i < m, f i < f m) ∧ (∀ i < m, g i < g m)) ∨
        ((∀ i < m, f m < f i) ∧ (∀ i < m, g m < g i)) :=
      extreme.imp
        (fun lo => ⟨before_low h hm lo.1,before_low e hp lo.2⟩)
        (fun hi => ⟨before_high h hm hi.1,before_high e hp hi.2⟩)
    have missingF : f m ∉ (range m).image f := by
      intro mem
      obtain ⟨i,hi,eq⟩ := mem_image.mp mem
      exact prev.elim (fun r => (r.1 i (mem_range.mp hi)).ne eq)
        (fun r => (r.1 i (mem_range.mp hi)).ne' eq)
    have missingG : g m ∉ (range m).image g := by
      intro mem
      obtain ⟨i,hi,eq⟩ := mem_image.mp mem
      exact prev.elim (fun r => (r.2 i (mem_range.mp hi)).ne eq)
        (fun r => (r.2 i (mem_range.mp hi)).ne' eq)
    have nextRange : range m.succ = insert m (range m) := by
      ext i
      rw [mem_range,mem_insert,mem_range]
      omega
    rw [nextRange,image_insert,image_insert] at sets
    have equal : f m = g m := by
      by_contra bad
      have fg : f m ∈ insert (g m) ((range m).image g) := sets ▸ mem_insert_self _ _
      have gf : g m ∈ insert (f m) ((range m).image f) := sets.symm ▸ mem_insert_self _ _
      obtain ⟨i,hi,ei⟩ := mem_image.mp ((mem_insert.mp gf).resolve_left (Ne.symm bad))
      obtain ⟨j,hj,ej⟩ := mem_image.mp ((mem_insert.mp fg).resolve_left bad)
      rcases prev with ⟨a,b⟩ | ⟨a,b⟩
      · have u := a i (mem_range.mp hi)
        have v := b j (mem_range.mp hj)
        omega
      have u := a i (mem_range.mp hi)
      have v := b j (mem_range.mp hj)
      omega
    rw [equal] at sets missingF
    have smaller : (insert (g m) ((range m).image f)).erase (g m) =
        (insert (g m) ((range m).image g)).erase (g m) :=
      congrArg (fun S : Finset ℕ => S.erase (g m)) sets
    rw [erase_insert missingF,erase_insert missingG] at smaller
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih (by omega) (by omega) (prev.elim
        (fun r => .inr ⟨fun j hj => (r.1 j hj).le,fun j hj => (r.2 j hj).le⟩)
        (fun r => .inl ⟨fun j hj => (r.1 j hj).le,fun j hj => (r.2 j hj).le⟩))
        smaller i lt
    rw [eq,equal]

/-- Before a minimum, the set of entries determines their order. -/
theorem recover_left (h : Reduced f n) (e : Reduced g p)
    (hm : m < n) (hq : q < p)
    (low : ∀ i < m, f m ≤ f i) (low' : ∀ i < q, g q ≤ g i)
    (sets : (range m).image f = (range q).image g) :
    m = q ∧ ∀ i < m, f i = g i := by
  have len := congrArg Finset.card sets
  rw [card_image_of_injOn (h.left_inj hm (.inl low)),
    card_image_of_injOn (e.left_inj hq (.inl low')),card_range,card_range] at len
  subst q
  exact ⟨rfl,recover h e hm hq (.inl ⟨low,low'⟩) sets⟩

end Reduced

/-- Load words on a unary chain of bags with a fixed boundary label. -/
def Typical (w : List ℕ) : Prop := Reduced (fun i => w.getD i 0) w.length

theorem Typical.length_le {w : List ℕ} {K : ℕ} (h : Typical w) (bound : ∀ x ∈ w, x ≤ K) :
    w.length ≤ 2*K+1 := by
  apply Reduced.length_le h
  intro i hi
  change w.getD i 0 ≤ K
  rw [List.getD_eq_getElem _ _ hi]
  exact bound _ (List.getElem_mem hi)

namespace Typical

def Minimum (w : List ℕ) (m : ℕ) : Prop :=
  m < w.length ∧ ∀ i < w.length, w.getD m 0 ≤ w.getD i 0

/-- The pivot index itself is not part of the code. -/
def summary (w : List ℕ) (m : ℕ) : ℕ × Finset ℕ × Finset ℕ :=
  (w.getD m 0, (range m).image (fun i => w.getD i 0),
    (range (w.length-1-m)).image (fun i => w.getD (w.length-1-i) 0))

theorem unique {w v : List ℕ} {m q : ℕ} (hw : Typical w) (hv : Typical v)
    (hm : Minimum w m) (hq : Minimum v q) (eq : summary w m = summary v q) :
    w = v := by
  unfold Typical at hw hv
  unfold summary at eq
  obtain ⟨pivot,rest⟩ := Prod.mk.inj eq
  obtain ⟨l,r⟩ := Prod.mk.inj rest
  obtain ⟨mw,lw⟩ := hm
  obtain ⟨qv,lv⟩ := hq
  obtain ⟨same,left⟩ := hw.recover_left hv mw qv
    (fun i hi => lw i (by omega)) (fun i hi => lv i (by omega)) l
  obtain ⟨size,right⟩ := hw.rev.recover_left hv.rev
    (m := w.length-1-m) (q := v.length-1-q) (by omega) (by omega)
    (fun i _ => by
      change w.getD (w.length-1-(w.length-1-m)) 0 ≤ w.getD (w.length-1-i) 0
      rw [show w.length-1-(w.length-1-m) = m by omega]
      exact lw _ (by omega))
    (fun i _ => by
      change v.getD (v.length-1-(v.length-1-q)) 0 ≤ v.getD (v.length-1-i) 0
      rw [show v.length-1-(v.length-1-q) = q by omega]
      exact lv _ (by omega)) r
  refine List.ext_getElem (by omega) fun i hi hj => ?_
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
  rcases lt_trichotomy i m with lt | atMin | gt
  · exact left i lt
  · rw [atMin]
    rw [← same] at pivot
    exact pivot
  have back := right (w.length-1-i) (by omega)
  change w.getD (w.length-1-(w.length-1-i)) 0 =
    v.getD (v.length-1-(w.length-1-i)) 0 at back
  rwa [show w.length-1-(w.length-1-i) = i by omega,
    show v.length-1-(w.length-1-i) = i by omega] at back

/-- A directory of distinct nonempty reduced words has singly
exponential size in the maximum load. -/
theorem card_le {K : ℕ} (W : Finset (List ℕ))
    (nonempty : ∀ w ∈ W, 0 < w.length) (ok : ∀ w ∈ W, Typical w)
    (bound : ∀ w ∈ W, ∀ x ∈ w, x ≤ K) :
    W.card ≤ (K+1) * (2^(K+1) * 2^(K+1)) := by
  have pick (w : List ℕ) : ∃ m, w ∈ W → Minimum w m := by
    by_cases hw : w ∈ W
    · obtain ⟨m,hm,low⟩ := exists_min_image (range w.length) (fun i => w.getD i 0)
        ⟨0,mem_range.mpr (nonempty w hw)⟩
      exact ⟨m,fun _ => ⟨mem_range.mp hm,fun i hi => low i (mem_range.mpr hi)⟩⟩
    exact ⟨0,fun mem => False.elim (hw mem)⟩
  choose pivot hp using pick
  let U := range (K+1)
  have count : W.card ≤ (U ×ˢ (U.powerset ×ˢ U.powerset)).card := by
    refine card_le_card_of_injOn (fun w => summary w (pivot w)) ?_ ?_
    · intro w hw
      have hm := (hp w hw).1
      have hit (i) (hi : i < w.length) : w.getD i 0 ∈ U := by
        rw [List.getD_eq_getElem _ _ hi]
        exact mem_range.mpr (Nat.lt_succ_of_le (bound w hw _ (List.getElem_mem hi)))
      change summary w (pivot w) ∈ U ×ˢ (U.powerset ×ˢ U.powerset)
      simp only [summary,mem_product,mem_powerset]
      refine ⟨hit _ hm,?_,?_⟩
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact hit i ((mem_range.mp hi).trans hm)
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hit (w.length-1-i) (by omega)
    intro w hw v hv eq
    exact unique (ok w hw) (ok v hv) (hp w hw) (hp v hv) eq
  simpa only [U,card_product,card_powerset,card_range] using count

end Typical

end HasseJump.Frontier.Profile
