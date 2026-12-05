import MatchingCapLeftLarge

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

def NoPairTriangle (G : SimpleGraph (V × Bool)) (S : Finset V) : Prop :=
  ∀ x y z : V × Bool, x.1 ∈ S → y.1 ∈ S → z.1 ∈ S →
    x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
    G.Adj x y → G.Adj x z → ¬ G.Adj y z

theorem no_pair_triangle_of_no_cycle_large (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k)
    (hno : ForbidsLength G (2*k)) : NoPairTriangle G S := by
  intro x y z hx hy hz hxy hxz hyz hXY hXZ hYZ
  exact left_triangle_forces_cycle_large G S hS k hk hc x y z
    hx hy hz hxy hxz hyz hXY hXZ hYZ hno

theorem not_special_of_no_pair_triangle (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hTri : NoPairTriangle G S) (hc : 4 ≤ S.card) (x : V × Bool) (hx : x.1 ∈ S) :
    ¬ Special G S x := by
  intro hsp
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := choose_three_labels (S.erase x.1) (by
    rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨hax,haS⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbx,hbS⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcx,hcS⟩ := Finset.mem_erase.mp hc'
  obtain ⟨u,_,h⟩ := hsp.shape
  exact hTri (a,!(u a)) (b,!(u b)) (c,!(u c)) haS hbS hcS hab hac hbc
    ((h a haS b hbS hax hbx hab _ _).mpr ⟨rfl,rfl⟩)
    ((h a haS c hcS hax hcx hac _ _).mpr ⟨rfl,rfl⟩)
    ((h b hbS c hcS hbx hcx hbc _ _).mpr ⟨rfl,rfl⟩)

theorem no_triangles_mono {G : SimpleGraph (V × Bool)} {S T : Finset V}
    (ht : NoPairTriangle G S) (h : T ⊆ S) : NoPairTriangle G T :=
  fun a b c ha hb hc ↦ ht a b c (h ha) (h hb) (h hc)

/-- In the absence of cross-pair triangles no special shape occurs on
four or more pairs. Hence even the length-three exception disappears. -/
theorem path_from_any_endpoint_of_no_triangles
    (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (ht : NoPairTriangle G S) (x : V × Bool)
    (hx : x.1 ∈ S) (l : ℕ) (hl : 3 ≤ l) (hc : l+1 ≤ S.card) :
    HasLen G S x l := by
  classical
  by_cases hC : HasCross G S x
  · exact compatible_path_of_non_special G l S hS x hx hC
      (not_special_of_no_pair_triangle G S ht (by omega) x hx) (by omega) hc
  · have hm := (cross_or_mate_cross G S hS x hx (by omega)).resolve_left hC
    have hx' : (mate x).1 ∈ S := hx
    have h := compatible_path_of_non_special G (l-1) S hS _ hx' hm
      (not_special_of_no_pair_triangle G S ht (by omega) _ hx') (by omega) (by omega)
    have hh := prefix_mate_when_no_cross G S hS x hx hC h
    simpa only [show l-1+1 = l by omega] using hh

theorem pair_ne_of_label_ne {x y : V × Bool} (h : x.1 ≠ y.1) : x ≠ y :=
  fun he ↦ h (congrArg Prod.fst he)

/-- Return-route certificate for Claim 4.5, once the path is selected. -/
theorem cycle_of_right_p3_return (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y z w : V × Bool)
    (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z)
    (hYZ : G.Adj (mate y) (mate z)) (hZW : G.Adj (mate z) (mate w))
    (hYW : G.Adj y (mate w))
    (l : ℕ) (hp : HasLen G (((S.erase x.1).erase y.1).erase z.1) (mate w) l) :
    ∃ p : G.Walk (mate w) (mate w), p.IsCycle ∧ p.length = l+5 := by
  obtain ⟨t,ht,hL⟩ := hp
  obtain ⟨r,hr,_,hrS,_⟩ := ht.exists_last
  have hS' (v : V × Bool) (hv : v ∈ mate w::t) :
      (v.1 ≠ x.1 ∧ v.1 ≠ y.1 ∧ v.1 ≠ z.1) ∧ v.1 ∈ S := by
    obtain ⟨hz,hh⟩ := Finset.mem_erase.mp (ht.mem_pairs v hv)
    obtain ⟨hy,hh⟩ := Finset.mem_erase.mp hh
    obtain ⟨hx,hs⟩ := Finset.mem_erase.mp hh
    exact ⟨⟨hx,hy,hz⟩,hs⟩
  obtain ⟨⟨hrx,hry,hrz⟩,hrS⟩ := hS' r (getLast?_mem_word hr)
  have noX : x ∉ mate w::t := fun h ↦ (hS' x h).1.1 rfl
  have noXm : mate x ∉ mate w::t := fun h ↦ (hS' (mate x) h).1.1 rfl
  have noY : y ∉ mate w::t := fun h ↦ (hS' y h).1.2.1 rfl
  have noYm : mate y ∉ mate w::t := fun h ↦ (hS' (mate y) h).1.2.1 rfl
  have noZ : z ∉ mate w::t := fun h ↦ (hS' z h).1.2.2 rfl
  have noZm : mate z ∉ mate w::t := fun h ↦ (hS' (mate z) h).1.2.2 rfl
  have noRm : mate r ∉ mate w::t := ht.last_mate_not_mem hr
  have hxM : G.Adj x (mate x) := hS.matched x.1 hx x.2
  have hyM : G.Adj y (mate y) := hS.matched y.1 hy y.2
  have hzM : G.Adj z (mate z) := hS.matched z.1 hz z.2
  have hrM : G.Adj r (mate r) := hS.matched r.1 hrS r.2
  have neq (a b : V × Bool) (h : a.1 ≠ b.1) : a ≠ b :=
    pair_ne_of_label_ne h
  have close (q : List (V × Bool)) (hs : q.length = 4)
      (hn : q.Nodup) (hd : ∀ v ∈ q, v ∉ mate w::t)
      (hchain : (r::(q++[mate w])).IsChain G.Adj) :
      ∃ p : G.Walk (mate w) (mate w), p.IsCycle ∧ p.length = l+5 := by
    obtain ⟨p,hp,hq⟩ := cycle_of_return G (mate w) r t q ht.adj_chain ht.nodup hr
      hchain hn hd (by omega)
    exact ⟨p,hp,by omega⟩
  rcases cross_contact_of_pair G S hS r x hrS hx hrx with h | h | h | h
  · apply close [x,y,mate y,mate z] rfl
    · simp [neq x y hxy,neq x (mate y) hxy,neq x (mate z) hxz,mate_ne y,
        (mate_ne y).symm,neq y (mate z) hyz,neq (mate y) (mate z) hyz]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,h,hXY,hyM,hYZ,hZW]
  · apply close [mate x,x,z,mate z] rfl
    · simp [mate_ne x,neq (mate x) z hxz,neq (mate x) (mate z) hxz,
        neq x z hxz,neq x (mate z) hxz,(mate_ne z).symm]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,h,hxM.symm,hXZ,hzM,hZW]
  · apply close [mate r,x,z,mate z] rfl
    · simp [neq (mate r) x hrx,neq (mate r) z hrz,neq (mate r) (mate z) hrz,
        neq x z hxz,neq x (mate z) hxz,(mate_ne z).symm]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,hrM,h,hXZ,hzM,hZW]
  · apply close [mate r,mate x,x,y] rfl
    · simp [neq (mate r) (mate x) hrx,neq (mate r) x hrx,neq (mate r) y hry,
        mate_ne x,neq (mate x) y hxy,neq x y hxy]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,hrM,h,hxM.symm,hXY,hYW]

theorem right_p3_oriented_forces_cycle_large
    (G : SimpleGraph (V × Bool)) (S : Finset V) (hS : StrongPairs G S)
    (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k) (ht : NoPairTriangle G S)
    (x y z w : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z)
    (hYZ : G.Adj (mate y) (mate z)) (hZW : G.Adj (mate z) (mate w))
    (hYW : G.Adj y (mate w)) :
    ∃ p : G.Walk (mate w) (mate w), p.IsCycle ∧ p.length = 2*k := by
  let A := S.erase x.1
  let B := A.erase y.1
  let T := B.erase z.1
  have hyA : y.1 ∈ A := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hzB : z.1 ∈ B := Finset.mem_erase.mpr
    ⟨hyz.symm,Finset.mem_erase.mpr ⟨hxz.symm,hz⟩⟩
  have hwT : (mate w).1 ∈ T := Finset.mem_erase.mpr
    ⟨hzw.symm,Finset.mem_erase.mpr ⟨hyw.symm,Finset.mem_erase.mpr ⟨hxw.symm,hw⟩⟩⟩
  have hC : T.card = 2*k-3 := by
    rw [show T.card = B.card-1 from Finset.card_erase_of_mem hzB,
      show B.card = A.card-1 from Finset.card_erase_of_mem hyA,
      show A.card = S.card-1 from Finset.card_erase_of_mem hx,hc]
    omega
  have hsub : T ⊆ S :=
    (Finset.erase_subset _ B).trans ((Finset.erase_subset _ A).trans (Finset.erase_subset _ S))
  have hp := path_from_any_endpoint_of_no_triangles G T (hS.mono hsub)
    (no_triangles_mono ht hsub) (mate w) hwT (2*k-5) (by omega) (by omega)
  obtain ⟨p,hp,hL⟩ := cycle_of_right_p3_return G S hS x y z w hx hy hz hxy hxz hyz
    hXY hXZ hYZ hZW hYW _ hp
  exact ⟨p,hp,by omega⟩

/-- Claim 4.5 for k≥4, including the length-three base after
excluding the special path shape via cross-pair triangle exclusion. -/
theorem no_right_fan_p3_large (G : SimpleGraph (V × Bool)) (S : Finset V) (hS : StrongPairs G S)
    (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k) (hno : ForbidsLength G (2*k))
    (x y z w : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z) (hXW : G.Adj x w)
    (hYZ : G.Adj (mate y) (mate z)) (hZW : G.Adj (mate z) (mate w)) :
    False := by
  have ht := no_pair_triangle_of_no_cycle_large G S hS k hk hc hno
  have hlu : ¬ G.Adj y w := ht x y w hx hy hw hxy hxw hyw hXY hXW
  have hru : ¬ G.Adj (mate y) (mate w) := ht (mate z) (mate y) (mate w)
    hz hy hw hyz.symm hzw hyw hYZ.symm hZW
  rcases cross_contact_of_pair G S hS y w hy hw hyw with h | h | h | h
  · exact hlu h
  · obtain ⟨p,hp,hL⟩ := right_p3_oriented_forces_cycle_large G S hS k hk hc ht
      x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw hXY hXZ hYZ hZW h
    exact hno ⟨mate w,p,hp,hL⟩
  · obtain ⟨p,hp,hL⟩ := right_p3_oriented_forces_cycle_large G S hS k hk hc ht
      x w z y hx hw hz hy hxw hxz hxy hzw.symm hyw.symm hyz.symm hXW hXZ hZW.symm hYZ.symm h.symm
    exact hno ⟨mate y,p,hp,hL⟩
  · exact hru h

#print axioms no_right_fan_p3_large
end StrongCliqueWeighted.PairPaths
