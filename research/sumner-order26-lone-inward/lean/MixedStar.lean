import Std

namespace MixedStar

structure Tournament (V : Type) where
  edge : V → V → Bool
  loopless : ∀ x, edge x x = false
  reverse : ∀ {x y}, x ≠ y → edge y x = !edge x y

def bit (b : Bool) : Nat := if b then 1 else 0

def total (f : V → Nat) : List V → Nat
  | [] => 0
  | x::l => f x + total f l

def out (T : Tournament V) (l : List V) (x : V) : Nat :=
  total (fun y => bit (T.edge x y)) l

def incoming (T : Tournament V) (l : List V) (x : V) : Nat :=
  total (fun y => bit (T.edge y x)) l

theorem total_congr (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x = g x) : total f l = total g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total]
    rw [h x (by simp), ih (fun z hz => h z (by simp [hz]))]

theorem total_add (l : List V) (f g : V → Nat) :
    total (fun x => f x+g x) l = total f l+total g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih]; omega

theorem total_const (l : List V) (k : Nat) :
    total (fun _ => k) l = l.length*k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.length_cons, ih, Nat.succ_mul]
    omega

theorem total_le (l : List V) (f : V → Nat) (k : Nat)
    (h : ∀ x ∈ l, f x ≤ k) : total f l ≤ l.length*k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

theorem total_eq_forces_eq (l : List V) (f : V → Nat) (k : Nat)
    (h : ∀ x ∈ l, f x ≤ k) (he : total f l = l.length*k) :
    ∀ x ∈ l, f x = k := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hY := h y (by simp)
    have hL : ∀ x ∈ l, f x ≤ k := fun x hx => h x (by simp [hx])
    have hSum := total_le l f k hL
    simp only [total, List.length_cons, Nat.succ_mul] at he
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih hL (by omega) x hx

theorem cross_sum (T : Tournament V) (l : List V) (x : V) (hx : x ∉ l) :
    out T l x + incoming T l x = l.length := by
  rw [out, incoming, ← total_add]
  have he : total (fun _ : V => 1) l = l.length := by simpa using total_const l 1
  rw [← he]
  apply total_congr
  intro y hy
  have hne : x ≠ y := fun h => hx (h ▸ hy)
  rw [T.reverse hne]
  cases T.edge x y <;> decide

def score (T : Tournament V) (l : List V) : Nat := total (out T l) l

theorem score_cons (T : Tournament V) (x : V) (l : List V) (hx : x ∉ l) :
    score T (x::l) = score T l + l.length := by
  unfold score
  change (bit (T.edge x x)+out T l x) +
      total (fun y => bit (T.edge y x)+out T l y) l = _
  rw [T.loopless, total_add]
  have h := cross_sum T l x hx
  change out T l x + total (fun y => bit (T.edge y x)) l = l.length at h
  change (0+out T l x) + (total (fun y => bit (T.edge y x)) l + total (out T l) l) = _
  omega

/-- The total degree identity, for every induced finite subtournament. -/
theorem double_score (T : Tournament V) (l : List V) (hl : l.Nodup) :
    2*score T l + l.length = l.length*l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hl
    have h := ih hL
    simp only [score_cons T x l hx, List.length_cons, Nat.succ_mul, Nat.mul_succ]
    omega

theorem exists_high (T : Tournament V) (l : List V) (hl : l.Nodup)
    (m : Nat) (hm : 0<m) (hStronger : 2*m ≤ l.length) :
    ∃ x ∈ l, m ≤ out T l x := by
  apply Classical.byContradiction
  intro h
  have hs : score T l ≤ l.length*(m-1) :=
    total_le l _ _ (fun x hx => by
      have hlt : ¬ m ≤ out T l x := fun hz => h ⟨x,hx,hz⟩
      omega)
  have hCount := double_score T l hl
  have hc := Nat.mul_le_mul_left 2 hs
  rw [← Nat.mul_assoc, Nat.mul_comm 2 l.length, Nat.mul_assoc] at hc
  have hlt : l.length*(2*(m-1)+1) < l.length*l.length :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hlt
  omega

theorem regular_from_cap (T : Tournament V) (l : List V) (hl : l.Nodup)
    (m : Nat) (hm : 0<m) (hn : l.length = 2*m-1)
    (h : ∀ x ∈ l, out T l x ≤ m-1) : ∀ x ∈ l, out T l x = m-1 := by
  apply total_eq_forces_eq l _ _ h
  have hCount := double_score T l hl
  have hLen : l.length = 2*(m-1)+1 := by omega
  have he : l.length*l.length = l.length*(2*(m-1)+1) := by rw [← hLen]
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm l.length 2, Nat.mul_assoc] at he
  change score T l = l.length*(m-1)
  omega


theorem total_erase_zero [DecidableEq V] (f : V → Nat) (l : List V)
    (s : V) (h : f s = 0) : total f (l.erase s) = total f l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases he : y=s
    · subst y
      rw [List.erase_cons_head]
      simp [total, h]
    · rw [List.erase_cons_tail (by simpa using he)]
      simp [total, ih]

def HasDegreePattern (T : Tournament V) (l : List V) (m : Nat) : Prop :=
  ∃ x ∈ l, (∃ y ∈ l, T.edge y x = true) ∧ m ≤ out T l x

/-- The non-induced oriented star with one leaf entering its center and
exactly m leaves leaving its center, with distinct named vertices. -/
def HasMixedStar (T : Tournament V) (l : List V) (m : Nat) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, y ≠ x ∧ T.edge y x = true ∧
    ∃ leaves : List V, leaves.Nodup ∧ leaves.length = m ∧
      ∀ z ∈ leaves, z ∈ l ∧ z ≠ x ∧ z ≠ y ∧ T.edge x z = true

theorem out_eq_length_filter (T : Tournament V) (l : List V) (x : V) :
    out T l x = (l.filter (T.edge x)).length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change bit (T.edge x y)+out T l x = _
    cases e : T.edge x y with
    | false => rw [List.filter_cons_of_neg (by simp [e])]; simp [bit,ih]
    | true => rw [List.filter_cons_of_pos e]; simp [bit,ih,Nat.add_comm]

theorem degreePattern_imp_mixed (T : Tournament V) (l : List V) (m : Nat)
    (hn : l.Nodup) :
    HasDegreePattern T l m → HasMixedStar T l m := by
  rintro ⟨x,hx,⟨y,hy,he⟩,hm⟩
  have hyx : y ≠ x := by intro h; subst y; rw [T.loopless] at he; contradiction
  let all := l.filter (T.edge x)
  have hall : m ≤ all.length := by simpa [all, ← out_eq_length_filter] using hm
  refine ⟨x,hx,y,hy,hyx,he,all.take m,?_,?_,?_⟩
  · exact (List.take_sublist ..).nodup (List.filter_sublist.nodup hn)
  · rw [List.length_take, Nat.min_eq_left hall]
  · intro z hz
    have hz' : z ∈ all := (List.take_sublist ..).subset hz
    obtain ⟨hzl,hxz⟩ := List.mem_filter.mp hz'
    refine ⟨hzl,?_,?_,hxz⟩
    · intro h; subst z; rw [T.loopless] at hxz; contradiction
    · intro h; subst z; rw [T.reverse hyx, he] at hxz; contradiction

theorem out_ge_leaves (T : Tournament V) (l leaves : List V) (x : V)
    (h1 : leaves.Nodup) (h2 : ∀ z ∈ leaves, z ∈ l ∧ T.edge x z = true) :
    leaves.length ≤ out T l x := by
  rw [out_eq_length_filter]
  exact List.Nodup.length_le_of_subset h1 (fun z hz => List.mem_filter.mpr (h2 z hz))

theorem mixed_iff_degreePattern (T : Tournament V) (l : List V) (m : Nat)
    (hn : l.Nodup) :
    HasMixedStar T l m ↔ HasDegreePattern T l m := by
  refine ⟨?_,degreePattern_imp_mixed T l m hn⟩
  rintro ⟨x,hx,y,hy,_,he,zs,hN,hLen,hZ⟩
  exact ⟨x,hx,⟨y,hy,he⟩,hLen ▸
    out_ge_leaves T l zs x hN (fun z hz => ⟨(hZ z hz).1,(hZ z hz).2.2.2⟩)⟩

def Source (T : Tournament V) (l : List V) (s : V) : Prop :=
  ∀ x ∈ l, T.edge x s = false

/-- Complete 2m-host obstruction: the avoiders of the mixed star are
exactly a universal source joined to a regular (2m−1)-tournament. -/
theorem avoid_iff_source_regular [DecidableEq V] (T : Tournament V)
    (l : List V) (m : Nat) (hm : 0<m) (hn : l.length = 2*m) (hN : l.Nodup) :
    ¬ HasMixedStar T l m ↔
      ∃ s ∈ l, Source T l s ∧ ∀ x ∈ l.erase s, out T (l.erase s) x = m-1 := by
  rw [mixed_iff_degreePattern T l m hN]
  constructor
  · intro h
    obtain ⟨s,hs,hsHigh⟩ := exists_high T l hN m hm (by omega)
    have hsource : Source T l s := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro he
      exact h ⟨s,hs,⟨x,hx,he⟩,hsHigh⟩
    refine ⟨s,hs,hsource,?_⟩
    apply regular_from_cap T (l.erase s) (hN.erase s) m hm
    · rw [List.length_erase_of_mem hs, hn]
    · intro x hx
      have hxl := List.mem_of_mem_erase hx
      have hxs : x ≠ s := fun he => hN.not_mem_erase (he ▸ hx)
      have hEdge : T.edge s x = true := by rw [T.reverse hxs, hsource x hxl]; decide
      have hlt : ¬ m ≤ out T l x := fun hHigh => h ⟨x,hxl,⟨s,hs,hEdge⟩,hHigh⟩
      have he : out T (l.erase s) x = out T l x :=
        total_erase_zero _ l s (by simp [bit,hsource x hxl])
      omega
  · rintro ⟨s,hs,hsource,hreg⟩ ⟨x,hx,⟨y,hy,hEdge⟩,hmx⟩
    by_cases he : x=s
    · subst x
      rw [hsource y hy] at hEdge
      contradiction
    · have hxr := (List.mem_erase_of_ne he).mpr hx
      have hr := hreg x hxr
      have ho : out T (l.erase s) x = out T l x :=
        total_erase_zero _ l s (by simp [bit,hsource x hx])
      omega

theorem finite_avoid_iff_source_regular (m : Nat) (hm : 0<m)
    (T : Tournament (Fin (2*m))) :
    ¬ HasMixedStar T (List.finRange (2*m)) m ↔
      ∃ s : Fin (2*m), Source T (List.finRange (2*m)) s ∧
        ∀ x ∈ (List.finRange (2*m)).erase s,
          out T ((List.finRange (2*m)).erase s) x = m-1 := by
  have h := avoid_iff_source_regular T _ m hm List.length_finRange (List.nodup_finRange _)
  simpa using h

/-- Above the obstruction order, every host contains the mixed star. -/
theorem mixed_of_large [DecidableEq V] (T : Tournament V) (l : List V)
    (m : Nat) (hm : 0<m) (hn : 2*m+1 ≤ l.length) (hN : l.Nodup) :
    HasMixedStar T l m := by
  apply degreePattern_imp_mixed T l m hN
  apply Classical.byContradiction
  intro h
  obtain ⟨s,hs,hsHigh⟩ := exists_high T l hN m hm (by omega)
  have hsource : Source T l s := by
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro he
    exact h ⟨s,hs,⟨x,hx,he⟩,hsHigh⟩
  have hLen := List.length_erase_of_mem hs
  obtain ⟨x,hx,hHigh⟩ := exists_high T (l.erase s) (hN.erase s) m hm (by omega)
  have hxl := List.mem_of_mem_erase hx
  have hxs : x ≠ s := fun he => hN.not_mem_erase (he ▸ hx)
  have hEdge : T.edge s x = true := by rw [T.reverse hxs, hsource x hxl]; decide
  have he : out T (l.erase s) x = out T l x :=
    total_erase_zero _ l s (by simp [bit,hsource x hxl])
  exact h ⟨x,hxl,⟨s,hs,hEdge⟩,he ▸ hHigh⟩

theorem source_unique (T : Tournament V) (l : List V) (s t : V)
    (hs : s ∈ l) (ht : t ∈ l) (hs' : Source T l s) (ht' : Source T l t) : s=t := by
  apply Classical.byContradiction
  intro hne
  have h := T.reverse hne
  rw [hs' t ht, ht' s hs] at h
  contradiction

def converse (T : Tournament V) : Tournament V where
  edge x y := T.edge y x
  loopless x := T.loopless x
  reverse h := T.reverse (Ne.symm h)

def Sink (T : Tournament V) (l : List V) (s : V) : Prop :=
  ∀ x ∈ l, T.edge s x = false

/-- Reversal classifies avoiders of the one-out-leaf, m-in-leaf star. -/
theorem avoid_reverse_iff_sink_regular [DecidableEq V] (T : Tournament V)
    (l : List V) (m : Nat) (hm : 0<m) (hn : l.length = 2*m) (hN : l.Nodup) :
    ¬ HasMixedStar (converse T) l m ↔
      ∃ s ∈ l, Sink T l s ∧ ∀ x ∈ l.erase s, incoming T (l.erase s) x = m-1 :=
  avoid_iff_source_regular (converse T) l m hm hn hN

#print axioms mixed_of_large
#print axioms source_unique
#print axioms avoid_reverse_iff_sink_regular
#print axioms double_score
#print axioms mixed_iff_degreePattern
#print axioms avoid_iff_source_regular
#print axioms finite_avoid_iff_source_regular

end MixedStar
