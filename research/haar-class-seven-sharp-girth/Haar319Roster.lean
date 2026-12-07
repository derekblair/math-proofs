import Lean

namespace Haar319
section Padding

variable {S : Type} (step : S → Fin 3 → S)

def nonbacktracking : List (Fin 3) → Bool
  | a :: b :: rest => (a != b) && nonbacktracking (b :: rest)
  | _ => true

theorem snoc_nonbacktracking (L : List (Fin 3)) (j : Fin 3)
    (h : nonbacktracking L = true) (e : L.getLast? ≠ some j) :
    nonbacktracking (L ++ [j]) = true := by
  induction L with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil =>
      have ne : a ≠ j := by simpa using e
      simp [nonbacktracking, ne]
    | cons b rest =>
      have parts : a ≠ b ∧ nonbacktracking (b::rest) = true := by
        simpa [nonbacktracking] using h
      have e' : (b::rest).getLast? ≠ some j := by simpa using e
      have h' := ih parts.2 e'
      simpa [nonbacktracking, parts.1] using h'

theorem common_port (L R : List (Fin 3)) :
    ∃ j : Fin 3, L.getLast? ≠ some j ∧ R.getLast? ≠ some j := by
  classical
  by_cases h₀ : L.getLast? ≠ some 0 ∧ R.getLast? ≠ some 0
  · exact ⟨0,h₀⟩
  by_cases h₁ : L.getLast? ≠ some 1 ∧ R.getLast? ≠ some 1
  · exact ⟨1,h₁⟩
  by_cases h₂ : L.getLast? ≠ some 2 ∧ R.getLast? ≠ some 2
  · exact ⟨2,h₂⟩
  exfalso
  have at_least_one (j : Fin 3)
      (h : ¬(L.getLast? ≠ some j ∧ R.getLast? ≠ some j)) :
      L.getLast? = some j ∨ R.getLast? = some j := by
    by_cases l : L.getLast? = some j
    · exact Or.inl l
    · exact Or.inr (Classical.byContradiction (fun r => h ⟨l,r⟩))
  rcases at_least_one 0 h₀ with h|h <;>
    rcases at_least_one 1 h₁ with j|j <;>
    rcases at_least_one 2 h₂ with k|k <;> simp_all

theorem pad_collision (s : S) (d k : Nat) (L R : List (Fin 3))
    (ll : L.length = k) (rl : R.length = k)
    (gl : nonbacktracking L = true) (gr : nonbacktracking R = true)
    (ne : L ≠ R) (eq : L.foldl step s = R.foldl step s) :
    ∃ A B : List (Fin 3), A.length = k+d ∧ B.length = k+d ∧
      nonbacktracking A = true ∧ nonbacktracking B = true ∧
      A ≠ B ∧ A.foldl step s = B.foldl step s := by
  induction d generalizing k L R with
  | zero => exact ⟨L,R,by simpa,by simpa,gl,gr,ne,eq⟩
  | succ d ih =>
    obtain ⟨j,hjL,hjR⟩ := common_port L R
    obtain ⟨A,B,al,bl,ag,bg,an,ae⟩ := ih (k+1) (L++[j]) (R++[j])
      (by simp [ll]) (by simp [rl]) (snoc_nonbacktracking L j gl hjL)
      (snoc_nonbacktracking R j gr hjR) (fun he => ne (List.append_cancel_right he))
      (by simp [List.foldl_append, eq])
    exact ⟨A,B,by omega,by omega,ag,bg,an,ae⟩

/-- An injective endpoint map on all nonbacktracking words at the chosen height
excludes every shorter equal-length half-path collision, without a simple suffix hypothesis. -/
theorem shorter_injective (s : S) (h k : Nat) (le : k ≤ h)
    (uniq : ∀ A B : List (Fin 3), A.length = h → B.length = h →
      nonbacktracking A = true → nonbacktracking B = true →
      A.foldl step s = B.foldl step s → A = B)
    (L R : List (Fin 3)) (ll : L.length = k) (rl : R.length = k)
    (gl : nonbacktracking L = true) (gr : nonbacktracking R = true)
    (eq : L.foldl step s = R.foldl step s) : L = R := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨A,B,al,bl,ag,bg,an,ae⟩ := pad_collision step s (h-k) k L R ll rl gl gr ne eq
  exact an (uniq A B (by omega) (by omega) ag bg ae)


def ports : List (Fin 3) := [0,1,2]

theorem port_mem (j : Fin 3) : j ∈ ports := by
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h with h|h|h
  · have e : j = 0 := Fin.ext h; simp [ports,e]
  · have e : j = 1 := Fin.ext h; simp [ports,e]
  · have e : j = 2 := Fin.ext h; simp [ports,e]

def enumeration (prev : Option (Fin 3)) : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => ports.flatMap fun j =>
    if prev = some j then [] else (enumeration (some j) n).map (j :: ·)

def compatible (prev : Option (Fin 3)) : List (Fin 3) → Prop
  | [] => True
  | j :: _ => prev ≠ some j

theorem roster_has (w : List (Fin 3)) (prev : Option (Fin 3))
    (hp : compatible prev w) (hw : nonbacktracking w = true) :
    w ∈ enumeration prev w.length := by
  induction w generalizing prev with
  | nil => simp [enumeration]
  | cons j tail ih =>
    change prev ≠ some j at hp
    have ht : compatible (some j) tail ∧ nonbacktracking tail = true := by
      cases tail with
      | nil => exact ⟨trivial,rfl⟩
      | cons k rest => simpa [compatible, nonbacktracking] using hw
    simp only [List.length_cons, enumeration, List.mem_flatMap]
    exact ⟨j,port_mem j,by simp [hp,ih _ ht.1 ht.2]⟩

theorem full_roster (w : List (Fin 3)) (h : Nat) (len : w.length = h)
    (hw : nonbacktracking w = true) : w ∈ enumeration none h := by
  subst h
  apply roster_has w none _ hw
  cases w <;> simp [compatible]

theorem nodup_map_unique {α β : Type} (f : α → β) (l : List α)
    (hn : (l.map f).Nodup) (a b : α) (ha : a ∈ l) (hb : b ∈ l)
    (eq : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with h|h <;> rcases List.mem_cons.mp hb with k|k
    · exact h.trans k.symm
    · subst a
      exact False.elim (hn.1 (List.mem_map.mpr ⟨b,k,eq.symm⟩))
    · subst b
      exact False.elim (hn.1 (List.mem_map.mpr ⟨a,h,eq⟩))
    · exact ih hn.2 h k

theorem no_short_half_collision (step : S → Fin 3 → S) (s : S)
    (h k : Nat) (le : k ≤ h)
    (nd : ((enumeration none h).map (fun w => w.foldl step s)).Nodup)
    (L R : List (Fin 3)) (ll : L.length = k) (rl : R.length = k)
    (gl : nonbacktracking L = true) (gr : nonbacktracking R = true)
    (eq : L.foldl step s = R.foldl step s) : L = R := by
  apply shorter_injective step s h k le _ L R ll rl gl gr eq
  intro A B al bl ag bg ae
  exact nodup_map_unique _ _ nd _ _ (full_roster A h al ag) (full_roster B h bl bg) ae

end Padding
#print axioms full_roster
#print axioms no_short_half_collision
#print axioms common_port
#print axioms pad_collision
#print axioms shorter_injective
end Haar319
