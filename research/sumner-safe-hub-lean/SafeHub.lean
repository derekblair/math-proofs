import MixedStar

namespace MixedStar

theorem total_mono_pointwise (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : total f l ≤ total g l := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    simp only [total]
    omega

theorem total_eq_pointwise (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) (he : total f l = total g l) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl : ∀ z ∈ l, f z ≤ g z := fun z hz => h z (by simp [hz])
    have hMono := total_mono_pointwise l f g hl
    simp only [total] at he
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact ih hl (by omega) y hy

theorem total_const_on_filter (l : List V) (f : V → Bool) (k : Nat) :
    total (fun x => if f x then k else 0) l = (l.filter f).length*k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change (if f x then k else 0)+total (fun x => if f x then k else 0) l = _
    cases e : f x with
    | false => rw [List.filter_cons_of_neg (by simp [e]), ih]; simp
    | true => rw [List.filter_cons_of_pos e, ih]; simp [Nat.succ_mul, Nat.add_comm]

theorem total_delta [DecidableEq V] (l : List V) (h : l.Nodup) (s : V)
    (hs : s ∈ l) (k : Nat) :
    total (fun x => if x=s then k else 0) l = k := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    simp only [total]
    by_cases he : x=s
    · subst x
      simp only [ite_true]
      have hz : total (fun x => if x=s then k else 0) l = total (fun _ => 0) l := by
        apply total_congr
        intro x hx'
        have he' : x ≠ s := fun hh => hx (hh ▸ hx')
        simp [he']
      rw [hz, total_const, Nat.mul_zero, Nat.add_zero]
    · simp only [he, ite_false, Nat.zero_add]
      exact ih hn ((List.mem_cons.mp hs).resolve_left (Ne.symm he))

def deficit (T : Tournament V) (l : List V) (m : Nat) (x : V) : Nat :=
  m-incoming T l x

theorem deficit_sum (T : Tournament V) (l : List V) (m : Nat)
    (hN : l.Nodup) (hL : l.length=2*m)
    (hCap : ∀ x ∈ l, incoming T l x ≤ m) :
    total (deficit T l m) l = m := by
  have hD := double_score (converse T) l hN
  have hS : total (fun x => incoming T l x + deficit T l m x) l = l.length*m := by
    rw [← total_const l m]
    apply total_congr
    intro x hx
    have h := hCap x hx
    unfold deficit
    omega
  rw [total_add] at hS
  change 2*total (incoming T l) l+l.length=l.length*l.length at hD
  rw [hL] at hS hD
  have hdQ : 2*m*(2*m)=4*(m*m) := by
    rw [show 2*m*(2*m) = 2*(m*(2*m)) by rw [Nat.mul_assoc]]
    rw [show m*(2*m)=2*(m*m) by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]]
    rw [← Nat.mul_assoc]
  rw [hdQ] at hD
  rw [Nat.mul_assoc] at hS
  omega

def Reaches2 (T : Tournament V) (l : List V) (p s : V) : Prop :=
  T.edge p s = true ∨ ∃ x ∈ l, T.edge p x = true ∧ T.edge x s = true

theorem exists_pred (T : Tournament V) (l : List V) (s : V)
    (ha : 0 < incoming T l s) : ∃ x ∈ l, T.edge x s = true := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    change 0 < bit (T.edge x s) + incoming T l s at ha
    cases he : T.edge x s with
    | true => exact ⟨x,by simp,he⟩
    | false =>
      simp [bit,he] at ha
      obtain ⟨y,hy,hys⟩ := ih ha
      exact ⟨y,by simp [hy],hys⟩

/-- One specified low target admits a high predecessor or a high two-step
predecessor. This statement does not need uniqueness of the low target. -/
theorem high_reaches_one [DecidableEq V] (T : Tournament V) (l : List V)
    (m : Nat) (hN : l.Nodup) (hSum : total (deficit T l m) l=m)
    (hCap : ∀ x ∈ l, incoming T l x ≤ m)
    (s : V) (hs : s ∈ l) (ha : 0 < incoming T l s)
    (hLow : incoming T l s+2 ≤ m) :
    ∃ p ∈ l, incoming T l p=m ∧ Reaches2 T l p s := by
  apply Classical.byContradiction
  intro hNo
  let f := fun x => (if x=s then deficit T l m s else 0) + bit (T.edge x s)
  have hLe : ∀ x ∈ l, f x ≤ deficit T l m x := by
    intro x hx
    by_cases hxs : x=s
    · subst x
      simp [f, T.loopless, bit]
    · simp only [f, hxs, ite_false, Nat.zero_add]
      cases he : T.edge x s with
      | false => simp [bit]
      | true =>
        have hxNot : incoming T l x ≠ m :=
          fun hHigh => hNo ⟨x,hx,hHigh,Or.inl he⟩
        have hxCap := hCap x hx
        change 1 ≤ m-incoming T l x
        omega
  have hExact : total f l = total (deficit T l m) l := by
    have hx := hCap s hs
    rw [show total f l = deficit T l m s + incoming T l s by
      unfold f
      rw [total_add, total_delta l hN s hs]
      rfl, hSum]
    unfold deficit
    omega
  have heq := total_eq_pointwise l f _ hLe hExact
  obtain ⟨x,hx,hxs⟩ := exists_pred T l s ha
  have hxne : x ≠ s := by intro hh; subst x; rw [T.loopless] at hxs; contradiction
  have hxDeg := heq x hx
  simp [f,hxne,hxs,bit,deficit] at hxDeg
  have hxCap := hCap x hx
  have allPred : ∀ y ∈ l, bit (T.edge y x) ≤ bit (T.edge y s) := by
    intro y hy
    cases hys : T.edge y s with
    | true => cases T.edge y x <;> decide
    | false =>
      have hyx : T.edge y x = false := by
        apply Bool.eq_false_iff.mpr
        intro hyxe
        by_cases hEq : y=s
        · subst y
          rw [T.reverse hxne, hxs] at hyxe
          contradiction
        · have hY := heq y hy
          simp [f,hEq,hys,bit,deficit] at hY
          have hCapY := hCap y hy
          have hYHigh : incoming T l y = m := by omega
          exact hNo ⟨y,hy,hYHigh,Or.inr ⟨x,hx,hyxe,hxs⟩⟩
      simp [bit,hyx]
  have hMono := total_mono_pointwise l _ _ allPred
  change incoming T l x ≤ incoming T l s at hMono
  omega

/-- Source-free host and cap m, with at most 24 total deficit.
One high vertex reaches every vertex at least 12 below the cap. -/
theorem safe_hub [DecidableEq V] (T : Tournament V) (l : List V)
    (m : Nat) (hm : 0<m) (h24 : m≤24) (hN : l.Nodup) (hL : l.length=2*m)
    (hPos : ∀ x ∈ l, 0<incoming T l x)
    (hCap : ∀ x ∈ l, incoming T l x≤m) :
    ∃ p ∈ l, incoming T l p=m ∧
      ∀ s ∈ l, incoming T l s+12≤m → Reaches2 T l p s := by
  let low : V → Bool := fun x => decide (incoming T l x+12≤m)
  let f : V → Nat := fun x => if low x then 12 else 0
  have hSum := deficit_sum T l m hN hL hCap
  have hLe : ∀ x ∈ l, f x≤deficit T l m x := by
    intro x hx
    by_cases he : incoming T l x+12≤m
    · simp [f,low,he,deficit]; omega
    · simp [f,low,he]
  have hF : total f l = (l.filter low).length*12 :=
    total_const_on_filter l low 12
  have hSL := total_mono_pointwise l f _ hLe
  rw [hSum,hF] at hSL
  have hHigh : ∃ p ∈ l, incoming T l p=m := by
    apply Classical.byContradiction
    intro hNo
    have hOne : ∀ x ∈ l, 1≤deficit T l m x := by
      intro x hx
      have hNe : incoming T l x ≠ m := fun e => hNo ⟨x,hx,e⟩
      have hC := hCap x hx
      unfold deficit
      omega
    have hM := total_mono_pointwise l (fun _ => 1) _ hOne
    rw [total_const,Nat.mul_one,hL,hSum] at hM
    omega
  have hMembership : ∀ x, x ∈ l.filter low ↔ x ∈ l ∧ incoming T l x+12≤m := by
    intro x
    simp [List.mem_filter,low]
  cases hList : l.filter low with
  | nil =>
    obtain ⟨p,hp,hpHigh⟩ := hHigh
    refine ⟨p,hp,hpHigh,?_⟩
    intro s hs hLow
    have he := (hMembership s).mpr ⟨hs,hLow⟩
    rw [hList] at he
    simp at he
  | cons s rest =>
    have hs : s ∈ l.filter low := by simp [hList]
    obtain ⟨hsL,hsLow⟩ := (hMembership s).mp hs
    cases rest with
    | nil =>
      obtain ⟨p,hp,hpHigh,hReach⟩ :=
        high_reaches_one T l m hN hSum hCap s hsL (hPos s hsL) (by omega)
      refine ⟨p,hp,hpHigh,?_⟩
      intro x hx hxLow
      have he := (hMembership x).mpr ⟨hx,hxLow⟩
      rw [hList] at he
      have hex : x=s := by simpa using he
      simpa [hex] using hReach
    | cons t rest =>
      cases rest with
      | cons u rest =>
        rw [hList] at hSL
        simp only [List.length_cons, Nat.succ_mul] at hSL
        omega
      | nil =>
        have ht : t ∈ l.filter low := by simp [hList]
        obtain ⟨htL,htLow⟩ := (hMembership t).mp ht
        have hMembers : (l.filter low).Nodup := List.filter_sublist.nodup hN
        rw [hList] at hMembers
        have hst : s ≠ t := by simpa using hMembers
        have hFS : total f l = total (deficit T l m) l := by
          rw [hF,hList,hSum]
          rw [hList] at hSL
          simp only [List.length_cons, List.length_nil] at hSL ⊢
          omega
        have hEx := total_eq_pointwise l f _ hLe hFS
        have hOthers : ∀ x ∈ l, x ≠ s → x ≠ t → incoming T l x=m := by
          intro x hx hxs hxt
          have hNL : ¬ incoming T l x+12≤m := by
            intro hLow
            have hMem := (hMembership x).mpr ⟨hx,hLow⟩
            rw [hList] at hMem
            simp [hxs,hxt] at hMem
          have hEq := hEx x hx
          have hC := hCap x hx
          simp [f,low,hNL,deficit] at hEq
          omega
        have hPair : ∀ a b : V, a ∈ l → a ≠ b → T.edge a b=true →
            (∀ x ∈ l, x ≠ a → x ≠ b → incoming T l x=m) →
            ∃ p ∈ l, incoming T l p=m ∧ Reaches2 T l p a ∧ Reaches2 T l p b := by
          intro a b ha hab he hOther
          obtain ⟨p,hp,hpa⟩ := exists_pred T l a (hPos a ha)
          have hpaNe : p ≠ a := by intro hh; subst p; rw [T.loopless] at hpa; contradiction
          have hpbNe : p ≠ b := by
            intro hh
            subst p
            rw [T.reverse hab, he] at hpa
            contradiction
          exact ⟨p,hp,hOther p hp hpaNe hpbNe,Or.inl hpa,Or.inr ⟨a,ha,hpa,he⟩⟩
        have hBoth : ∃ p ∈ l, incoming T l p=m ∧ Reaches2 T l p s ∧ Reaches2 T l p t := by
          cases he : T.edge s t with
          | true => exact hPair s t hsL hst he hOthers
          | false =>
            have hts : T.edge t s=true := by rw [T.reverse hst,he]; rfl
            obtain ⟨p,hp,hpHigh,hPt,hPs⟩ := hPair t s htL (Ne.symm hst) hts
              (fun x hx hxt hxs => hOthers x hx hxs hxt)
            exact ⟨p,hp,hpHigh,hPs,hPt⟩
        obtain ⟨p,hp,hpHigh,hPs,hPt⟩ := hBoth
        refine ⟨p,hp,hpHigh,?_⟩
        intro x hx hLow
        have he := (hMembership x).mpr ⟨hx,hLow⟩
        rw [hList] at he
        have hEither : x=s ∨ x=t := by simpa using he
        rcases hEither with rfl | rfl
        · exact hPs
        · exact hPt

/-- The literal #219 parameters: source-free, and low means indegree at
most m−12, with m = 22, 23 or 24. -/
theorem safe_hub_22_24 (m : Nat) (hm : 22≤m ∧ m≤24)
    (T : Tournament (Fin (2*m)))
    (hPos : ∀ x, 0<incoming T (List.finRange (2*m)) x)
    (hCap : ∀ x, incoming T (List.finRange (2*m)) x≤m) :
    ∃ p, incoming T (List.finRange (2*m)) p=m ∧ ∀ s,
      incoming T (List.finRange (2*m)) s≤m-12 →
      Reaches2 T (List.finRange (2*m)) p s := by
  obtain ⟨p,hp,hP,hReach⟩ := safe_hub T (List.finRange (2*m)) m
    (by omega) hm.2 (List.nodup_finRange _) List.length_finRange (fun x _ => hPos x)
    (fun x _ => hCap x)
  exact ⟨p,hP,fun s hs => hReach s (List.mem_finRange s) (by omega)⟩

#print axioms safe_hub
#print axioms safe_hub_22_24
#print axioms total_eq_pointwise
#print axioms deficit_sum
#print axioms high_reaches_one

end MixedStar
