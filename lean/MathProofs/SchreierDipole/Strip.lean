import MathProofs.SchreierDipole.Palette

/-! A direct split at the five strip widths. A first return in a
bounded interval determines the whole lattice, including its twist. -/
namespace SchreierDipole.Strip

structure Model where
  slope : ℤ
  rows : ℤ
  width : ℕ
  deriving DecidableEq

def models : List Model := [⟨0,1,2⟩, ⟨2,1,7⟩, ⟨3,1,9⟩, ⟨0,2,3⟩, ⟨0,3,4⟩]

variable (L : AddSubgroup Site) (m : Model)

def Along : Prop :=
  (-m.slope,m.rows) ∈ L ∧ ∀ j : ℤ, 0 < j → j < m.rows → (0,j) ∉ L

def ClearTo (d : ℤ) (w : ℕ) : Prop :=
  ∀ i : ℤ, 0 < i → i ≤ (w : ℤ) → ∀ j : ℤ, 0 ≤ j → j < d → (i,j) ∉ L

def Long : Prop := ∃ m ∈ models, Along L m ∧ ClearTo L m.rows m.width

theorem along (h : ∃ d ∈ Palette.forms, d ∈ L) : ∃ m ∈ models, Along L m := by
  have mono (a : ℤ) (hm : (⟨a,1,if a = 0 then 2 else if a = 2 then 7 else 9⟩ : Model) ∈ models)
      (rel : (-a, (1:ℤ)) ∈ L) : ∃ m ∈ models, Along L m := by
    refine ⟨_,hm,rel,?_⟩
    change ∀ j : ℤ, 0 < j → j < 1 → _
    intros
    omega
  by_cases hz : ((0,1) : Site) ∈ L
  · exact mono 0 (by decide) hz
  obtain ⟨d,hd,rel⟩ := h
  simp only [Palette.forms, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · contradiction
  · refine ⟨⟨0,2,3⟩,by decide,rel,?_⟩
    change ∀ j : ℤ, 0 < j → j < 2 → _
    intro j hj he
    rwa [show j = 1 by omega]
  · refine ⟨⟨0,3,4⟩,by decide,rel,?_⟩
    change ∀ j : ℤ, 0 < j → j < 3 → _
    intro j hj he mem
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact hz mem
    · exact hz (L.sub_mem rel mem)
  · exact mono 2 (by decide) rel
  · exact mono 3 (by decide) rel

structure Box where
  k : ℤ
  d : ℤ
  q : ℤ
  t : ℤ
  deriving DecidableEq

def boxes : List Box :=
  models.flatMap fun s => (List.range s.width).flatMap fun (i : ℕ) =>
    (List.range s.rows.toNat).map fun (j : ℕ) => ⟨s.slope,s.rows,(i:ℤ)+1,j⟩

variable (b : Box)

structure First : Prop where
  qpos : 0 < b.q
  dpos : 0 < b.d
  type : b.k = 0 ∨ (b.d = 1 ∧ b.t = 0)
  vert : (-b.k,b.d) ∈ L
  horiz : (b.q,b.t) ∈ L
  vmin : ∀ j : ℤ, 0 < j → j < b.d → (0,j) ∉ L
  hmin : ∀ i : ℤ, 0 < i → i < b.q → ∀ j : ℤ, 0 ≤ j → j < b.d → (i,j) ∉ L

def reduce (u : Site) : Site :=
  let x := u.1 + b.k*u.2
  (x%b.q, (u.2 - b.t*(x/b.q))%b.d)

def Reads (f : Site → Site) : Prop := ∀ u, u ∈ L ↔ f u = 0

theorem read (h : First L b) : Reads L (reduce b) := by
  intro u
  let x := u.1 + b.k*u.2
  let y := u.2 - b.t*(x/b.q)
  have e : u = reduce b u + ((x/b.q) • ((b.q,b.t) : Site) + (y/b.d) • ((-b.k,b.d) : Site)) := by
    have ex := Int.emod_add_mul_ediv x b.q
    have ey := Int.emod_add_mul_ediv y b.d
    change u = (x%b.q,y%b.d) + _
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      simp only [zsmul_eq_mul, Int.cast_id]
      rw [mul_comm _ b.q, mul_neg, mul_comm _ b.k]
      rcases h.type with h₀ | ⟨h₁,h₂⟩
      · simp [x,h₀] at ex ⊢
        omega
      · simp [h₁,h₂,y]
        unfold x at *
        omega
    · simp only [Prod.snd_add, Prod.smul_snd]
      simp only [zsmul_eq_mul, Int.cast_id]
      rw [mul_comm _ b.d, mul_comm _ b.t]
      unfold y at *
      omega
  have same : u ∈ L ↔ reduce b u ∈ L := by
    calc
      _ ↔ reduce b u + ((x/b.q) • ((b.q,b.t) : Site) + (y/b.d) • ((-b.k,b.d) : Site)) ∈ L :=
        iff_of_eq (congrArg (· ∈ L) e)
      _ ↔ _ := L.add_mem_cancel_right (L.add_mem (L.zsmul_mem h.horiz _) (L.zsmul_mem h.vert _))
  rw [same]
  change (x%b.q,y%b.d) ∈ L ↔ (x%b.q,y%b.d) = ((0,0) : Site)
  constructor
  · intro mem
    have ex : x%b.q = 0 := by
      have n := Int.emod_nonneg x h.qpos.ne'
      by_contra hn
      exact h.hmin _ (by omega : 0 < x%b.q) (Int.emod_lt_of_pos _ h.qpos) _
        (Int.emod_nonneg y h.dpos.ne') (Int.emod_lt_of_pos _ h.dpos) mem
    rw [ex] at mem ⊢
    have ey : y%b.d = 0 := by
      have n := Int.emod_nonneg y h.dpos.ne'
      by_contra hn
      exact h.vmin _ (by omega : 0 < y%b.d) (Int.emod_lt_of_pos _ h.dpos) mem
    rw [ey]
  · intro eq
    exact eq.symm ▸ L.zero_mem

theorem split (h : ∃ d ∈ Palette.forms, d ∈ L) :
    Long L ∨ ∃ b ∈ boxes, Reads L (reduce b) := by
  classical
  obtain ⟨s,hm,ht,hv⟩ := along L h
  have geom : 0 < s.rows ∧ (s.slope = 0 ∨ s.rows = 1) := by
    have : ∀ t ∈ models, 0 < t.rows ∧ (t.slope = 0 ∨ t.rows = 1) := by decide
    exact this s hm
  by_cases hl : ClearTo L s.rows s.width
  · exact Or.inl ⟨s,hm,⟨ht,hv⟩,hl⟩
  right
  let hit (i : ℕ) := ∃ j : ℤ, 0 ≤ j ∧ j < s.rows ∧ (((i:ℤ)+1,j) : Site) ∈ L
  unfold ClearTo at hl
  push Not at hl
  obtain ⟨i,ip,le,j,lo,hi,mem⟩ := hl
  have hx : ∃ n, hit n := by
    refine ⟨(i-1).toNat, j, lo, hi, ?_⟩
    rwa [show (((i-1).toNat:ℤ)+1) = i by omega]
  let n := Nat.find hx
  have hn : n < s.width := by
    have en : hit (i-1).toNat := by
      refine ⟨j,lo,hi,?_⟩
      rwa [show (((i-1).toNat:ℤ)+1) = i by omega]
    have : n ≤ (i-1).toNat := Nat.find_min' hx en
    omega
  obtain ⟨r,hr,he,hp⟩ := Nat.find_spec hx
  let p : Box := ⟨s.slope,s.rows,(n:ℤ)+1,r⟩
  have hb : p ∈ boxes := by
    apply List.mem_flatMap.mpr
    refine ⟨s,hm,List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,?_⟩⟩
    refine List.mem_map.mpr ⟨r.toNat,List.mem_range.mpr (by omega),?_⟩
    simp [p,Int.toNat_of_nonneg hr]
  refine ⟨p,hb,read L p ⟨by simp [p],geom.1,?_,ht,hp,hv,?_⟩⟩
  · change s.slope = 0 ∨ (s.rows = 1 ∧ r = 0)
    rcases geom.2 with a|a
    · exact Or.inl a
    · exact Or.inr ⟨a, by omega⟩
  · intro a ha ha' c hc hc' bad
    change a < (n:ℤ)+1 at ha'
    have ea : hit (a-1).toNat := by
      refine ⟨c,hc,hc',?_⟩
      rwa [show (((a-1).toNat:ℤ)+1) = a by omega]
    have : n ≤ (a-1).toNat := Nat.find_min' hx ea
    omega

end SchreierDipole.Strip
