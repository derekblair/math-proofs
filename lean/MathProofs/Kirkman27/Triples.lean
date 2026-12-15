import MathProofs.Kirkman27.Orbits

namespace Kirkman27.Rotational

def member (t x : Nat) :=
  x = vertexAt t 0 ∨ x = vertexAt t 1 ∨ x = vertexAt t 2

theorem mem_v {a : Nat} (t : Nat) (ha : a < 3) : member t (vertexAt t a) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [member]

theorem mem_iff {t x : Nat} :
    member t x ↔ ∃ a, a < 3 ∧ vertexAt t a = x := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact mem_v t ha

theorem read {t : Nat} (h : ordered t = true) :
    (∀ x, member t x → residual x = true) ∧
    vertexAt t 0 < vertexAt t 1 ∧ vertexAt t 1 < vertexAt t 2 ∧
    triple (vertexAt t 0) (vertexAt t 1) (vertexAt t 2) = t := by
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  refine ⟨?_,d,e,f⟩
  rintro _ (rfl|rfl|rfl) <;> assumption

theorem sorted {t u : Nat} (ht : ordered t = true) (hu : ordered u = true)
    (e : ∀ x, member t x ↔ member u x) : t = u := by
  obtain ⟨_,a,b,c⟩ := read ht
  obtain ⟨_,d,f,g⟩ := read hu
  have h (i : Nat) (hi : i < 3) := And.intro
    ((e _).mp (mem_v t hi)) ((e _).mpr (mem_v u hi))
  have x := h 0 (by decide)
  have y := h 1 (by decide)
  have z := h 2 (by decide)
  unfold member at x y z
  have l : vertexAt t 0 = vertexAt u 0 := by omega
  have r : vertexAt t 2 = vertexAt u 2 := by omega
  have m : vertexAt t 1 = vertexAt u 1 := by omega
  rw [l,m,r,g] at c
  exact c.symm

theorem make {x y z : Nat} (xv : residual x = true) (yv : residual y = true)
    (zv : residual z = true) (xy : x < y) (yz : y < z) :
    ∃ t, ordered t = true ∧ ∀ p, member t p ↔ p = x ∨ p = y ∨ p = z := by
  have vz := of_decide_eq_true (Bool.and_eq_true_iff.mp zv).1
  have a : vertexAt (triple x y z) 0 = x := by
    change (x+128*y+16384*z) % 128 = x
    omega
  have b : vertexAt (triple x y z) 1 = y := by
    change ((x+128*y+16384*z) >>> 7) % 128 = y
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have c : vertexAt (triple x y z) 2 = z := by
    change ((x+128*y+16384*z) >>> 14) % 128 = z
    rw [Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨triple x y z,by simp [ordered,a,b,c,xy,yz,xv,yv,zv], by simp [member,a,b,c]⟩

theorem arrange {x y z : Nat} (xv : residual x = true) (yv : residual y = true)
    (zv : residual z = true) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ t, ordered t = true ∧ ∀ p, member t p ↔ p = x ∨ p = y ∨ p = z := by
  have h : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact make xv yv zv a b
  · simpa only [or_comm,or_left_comm,or_assoc] using make xv zv yv a b
  · simpa only [or_comm,or_left_comm,or_assoc] using make yv xv zv a b
  · simpa only [or_comm,or_left_comm,or_assoc] using make yv zv xv a b
  · simpa only [or_comm,or_left_comm,or_assoc] using make zv xv yv a b
  · simpa only [or_comm,or_left_comm,or_assoc] using make zv yv xv a b

theorem endpoints {t a : Nat} (ht : ordered t = true) (ha : a < 3) :
    member t (small (side t a)) ∧ member t (large (side t a)) := by
  have lt (i : Nat) (hi : i < 3) : vertexAt t i < 26 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ((read ht).1 _ (mem_v _ hi))).1
  have b := lt 1 (by decide)
  have c := lt 2 (by decide)
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [member,small,large,side,key] <;> omega

theorem exists_side {t x y : Nat} (ht : ordered t = true)
    (mx : member t x) (my : member t y) (lt : x < y) : ∃ a, a < 3 ∧ side t a = key x y := by
  obtain ⟨_,h0,h1,_⟩ := read ht
  rcases mx with rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl
  all_goals first | omega | exact ⟨0,by decide,rfl⟩ | exact ⟨1,by decide,rfl⟩ | exact ⟨2,by decide,rfl⟩

theorem same_side {t a b : Nat} (ht : ordered t = true) (ha : a < 3) (hb : b < 3)
    (h : side t a = side t b) : a = b := by
  obtain ⟨_,h0,h1,_⟩ := read ht
  simp only [side,key] at h
  split at h <;> split at h <;> try split at h <;> try split at h
  all_goals omega

end Kirkman27.Rotational
