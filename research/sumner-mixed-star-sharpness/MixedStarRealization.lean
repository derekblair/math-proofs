import MixedStar

namespace MixedStar

def twinBoost (T : Tournament V) (part : V → Bool) : Tournament (Option (Option V)) where
  edge
    | none, none => false
    | some none, some none => false
    | none, some none => true
    | some none, none => false
    | none, some (some y) => part y
    | some none, some (some y) => !(part y)
    | some (some x), none => !(part x)
    | some (some x), some none => part x
    | some (some x), some (some y) => T.edge x y
  loopless x := by
    rcases x with _ | (_|x)
    · rfl
    · rfl
    · exact T.loopless x
  reverse {x y} h := by
    rcases x with _ | (_|x) <;> rcases y with _ | (_|y)
    all_goals try contradiction
    all_goals try rfl
    all_goals try (simp at h ⊢; done)
    exact T.reverse (fun hh => h (by simp [hh]))

theorem total_map_embed (l : List V) (g : W → Nat) (f : V → W) :
    total g (l.map f) = total (fun x => g (f x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [total, ih]

theorem bit_add_not (b : Bool) : bit b+bit (!b) = 1 := by cases b <;> decide

def embedTwice (v : V) : Option (Option V) := some (some v)

def boostList (l : List V) : List (Option (Option V)) :=
  none :: some none :: l.map embedTwice

theorem boostList_nodup {l : List V} (h : l.Nodup) : (boostList l).Nodup := by
  simp only [boostList, List.nodup_cons]
  refine ⟨?_,?_,(List.Pairwise.map embedTwice ?_ h)⟩
  · simp [embedTwice]
  · simp [embedTwice]
  · intro x y hne hh
    exact hne (by simpa [embedTwice] using hh)

theorem twin_regular (T : Tournament V) (l : List V) (k : Nat)
    (hLen : l.length=2*k+1) (hr : ∀ v ∈ l, out T l v = k)
    (part : V → Bool) (hPart : total (fun v => bit (part v)) l = k) :
    ∀ x ∈ boostList l, out (twinBoost T part) (boostList l) x = k+1 := by
  have hComp : total (fun v => bit (!(part v))) l = k+1 := by
    have h := total_add l (fun v => bit (part v)) (fun v => bit (!(part v)))
    simp only [bit_add_not] at h
    rw [total_const, Nat.mul_one, hLen, hPart] at h
    omega
  intro x hx
  have hx' : x = none ∨ x = some none ∨ ∃ v ∈ l, embedTwice v = x := by
    simpa only [boostList, List.mem_cons, List.mem_map] using hx
  rcases hx' with rfl | rfl | ⟨v,hv,rfl⟩
  · change 0+(1+total _ (l.map embedTwice)) = k+1
    rw [total_map_embed]; change 0+(1+total (fun v => bit (part v)) l) = k+1
    omega
  · change 0+(0+total _ (l.map embedTwice)) = k+1
    rw [total_map_embed]; change 0+(0+total (fun v => bit (!(part v))) l) = k+1
    omega
  · change bit (!(part v))+(bit (part v)+total _ (l.map embedTwice)) = k+1
    rw [total_map_embed]; change bit (!(part v))+(bit (part v)+out T l v) = k+1
    have h := bit_add_not (part v)
    have hh := hr v hv
    omega

theorem total_bit_filter (part : V → Bool) (l : List V) :
    total (fun v => bit (part v)) l = (l.filter part).length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change bit (part v)+total (fun v => bit (part v)) l = _
    cases e : part v with
    | false => rw [List.filter_cons_of_neg (by simp [e])]; rw [ih]; simp [bit]
    | true => rw [List.filter_cons_of_pos e]; rw [ih]; simp [bit,Nat.add_comm]

theorem filter_mem_take [DecidableEq V] (l : List V) (k : Nat) (h : l.Nodup) :
    l.filter (fun v => decide (v ∈ l.take k)) = l.take k := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.mem_cons]
      rw [List.filter_cons_of_pos (p := fun v => decide (v=x ∨ v∈l.take k)) (by simp)]
      congr 1
      calc
        _ = l.filter (fun v => decide (v ∈ l.take k)) := by
          apply List.filter_congr
          intro v hv
          have hne : v ≠ x := fun h => hx (h ▸ hv)
          simp [hne]
        _ = _ := ih k hn

theorem regular_exists (k : Nat) :
    ∃ (V : Type) (T : Tournament V) (l : List V), l.Nodup ∧ l.length=2*k+1 ∧
      ∀ x ∈ l, out T l x=k := by
  induction k with
  | zero =>
    let t : Tournament Unit := ⟨fun _ _ => false,fun _ => rfl,fun h => False.elim (h rfl)⟩
    refine ⟨Unit,t,[()],by simp,by decide,?_⟩
    intro x hx
    cases x
    rfl
  | succ k ih =>
    obtain ⟨V,T,l,hN,hLen,hr⟩ := ih
    classical
    let part : V → Bool := fun v => decide (v ∈ l.take k)
    have hPart : total (fun v => bit (part v)) l = k := by
      rw [total_bit_filter]
      change (l.filter (fun v => decide (v ∈ l.take k))).length = k
      rw [filter_mem_take l k hN, List.length_take]
      omega
    refine ⟨Option (Option V),twinBoost T part,boostList l,boostList_nodup hN,?_,?_⟩
    · simp [boostList,hLen]; omega
    · exact twin_regular T l k hLen hr part hPart

def adjoinSource (T : Tournament V) : Tournament (Option V) where
  edge
    | none, none => false
    | none, some _ => true
    | some _, none => false
    | some x, some y => T.edge x y
  loopless x := by cases x with | none => rfl | some x => exact T.loopless x
  reverse {x y} h := by
    rcases x with _|x <;> rcases y with _|y
    all_goals try contradiction
    all_goals try rfl
    exact T.reverse (fun hh => h (by simp [hh]))

/-- Explicit family realizes the exact mixed-star obstruction at order 2m. -/
theorem avoiders_exist (m : Nat) (hm : 0<m) :
    ∃ (V : Type) (T : Tournament V) (l : List V), l.Nodup ∧ l.length=2*m ∧
      ¬ HasMixedStar T l m := by
  obtain ⟨V,T,l,hN,hLen,hR⟩ := regular_exists (m-1)
  classical
  let z := none :: l.map some
  have hz : z.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp, List.Pairwise.map some ?_ hN⟩
    intro x y hxy he
    exact hxy (Option.some.inj he)
  have hzn : z.length = 2*m := by simp [z,hLen]; omega
  refine ⟨Option V,adjoinSource T,z,hz,hzn,
    (avoid_iff_source_regular (adjoinSource T) z m hm hzn hz).mpr ?_⟩
  refine ⟨none,by simp [z],?_,?_⟩
  · intro x hx
    cases x <;> rfl
  · change ∀ x ∈ ((none :: l.map some : List (Option V)).erase none),
      out (adjoinSource T) ((none :: l.map some : List (Option V)).erase none) x = m-1
    rw [List.erase_cons_head]
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    change total _ (l.map some) = m-1
    rw [total_map_embed]
    exact hR v hv

#print axioms regular_exists
#print axioms avoiders_exist

end MixedStar
