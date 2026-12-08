import Haar319GraphBridge

namespace Haar319.GraphBridge
variable {S : Type} (step : S → Fin 3 → S)

/-- The vertices strictly after index i, for n successive edges. -/
def segment (f : Nat → S) (i : Nat) : Nat → List S
  | 0 => []
  | n+1 => f (i+1) :: segment f (i+1) n

@[simp] theorem segment_length (f : Nat → S) (i n : Nat) :
    (segment f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [segment, ih]

theorem segment_endpoint (f : Nat → S) (i n : Nat) :
    (segment f i n).foldl (fun _ v => v) (f i) = f (i+n) := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    change (segment f (i+1) n).foldl (fun _ v => v) (f (i+1)) = f (i+(n+1))
    rw [ih]
    congr 1
    omega

theorem segment_mem {f : Nat → S} {i n : Nat} {x : S} :
    x ∈ segment f i n → ∃ j, i < j ∧ j ≤ i+n ∧ x = f j := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    intro h
    rcases List.mem_cons.mp h with e|ht
    · exact ⟨i+1,by omega,by omega,e⟩
    · obtain ⟨j, jl, ju, eq⟩ := ih ht
      exact ⟨j,by omega,by omega,eq⟩

theorem segment_path (f : Nat → S) (i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n → ∃ c, step (f j) c = f (j+1)) :
    Path step (f i) (segment f i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact ⟨h i (by omega) (by omega), ih (i+1) (fun j jl ju => h j (by omega) (by omega))⟩

theorem segment_simple (f : Nat → S) (i n : Nat)
    (h : ∀ a b, i ≤ a → a ≤ i+n → i ≤ b → b ≤ i+n → f a = f b → a = b) :
    (f i :: segment f i n).Nodup := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (i+1) (fun a b ha ha' hb hb' => h a b (by omega) (by omega) (by omega) (by omega))⟩
    intro hm
    obtain ⟨j, jl, ju, eq⟩ := segment_mem hm
    have e := h i j (by omega) (by omega) (by omega) (by omega) eq
    omega

/-- A genuine indexed simple even cycle, whose distinguished vertex is
normalizable to the certificate root, contradicts short endpoint injectivity. -/
theorem no_short_even_cycle
    (inv : ∀ (u : S) (i : Fin 3), step (step u i) i = u)
    (start : S) (height k : Nat) (hk : 2 ≤ k) (kh : k ≤ height)
    (uniq : ∀ A B : List (Fin 3), A.length = height → B.length = height →
      Haar319.nonbacktracking A = true → Haar319.nonbacktracking B = true →
      A.foldl step start = B.foldl step start → A = B)
    (v : Fin (2*k) → S) (simple : ∀ a b, v a = v b → a = b)
    (edge : ∀ i : Fin (2*k), ∃ c,
      step (v i) c = v ⟨(i.val+1)%(2*k), Nat.mod_lt _ (by omega)⟩)
    (shift : S → S)
    (comm : ∀ z i, shift (step z i) = step (shift z) i)
    (origin : shift (v ⟨0, by omega⟩) = start) : False := by
  let f : Nat → S := fun i => v ⟨i%(2*k),Nat.mod_lt _ (by omega)⟩
  let g : Nat → S := fun i => f (2*k-i)
  have root : g 0 = f 0 := by simp [g, f]
  have root' : shift (f 0) = start := by simpa [f] using origin
  have fe (i : Nat) (hi : i < 2*k) : ∃ c, step (f i) c = f (i+1) := by
    simpa only [f, Nat.mod_eq_of_lt hi] using edge ⟨i,hi⟩
  have ge (i : Nat) (hi : i < k) : ∃ c, step (g i) c = g (i+1) := by
    obtain ⟨c,hc⟩ := fe (2*k-(i+1)) (by omega)
    have e : 2*k-(i+1)+1 = 2*k-i := by omega
    rw [e] at hc
    refine ⟨c,?_⟩
    change step (f (2*k-i)) c = f (2*k-(i+1))
    rw [← hc, inv]
  have fi (a b : Nat) (ha : a < 2*k) (hb : b < 2*k) (e : f a = f b) : a = b := by
    have h := congrArg Fin.val (simple _ _ e)
    simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
  have gi (a b : Nat) (ha : a ≤ k) (hb : b ≤ k) (e : g a = g b) : a = b := by
    by_cases az : a = 0 <;> by_cases bz : b = 0
    · omega
    · subst a
      rw [root] at e
      have he : 0 = 2*k-b := fi _ _ (by omega) (by omega) e
      omega
    · subst b
      rw [root] at e
      have he : 2*k-a = 0 := fi _ _ (by omega) (by omega) e
      omega
    · have he : 2*k-a = 2*k-b := fi _ _ (by omega) (by omega) e
      omega
  have px := segment_path step f 0 k (fun i _ hi => fe i (by omega))
  have py := segment_path step g 0 k (fun i _ hi => ge i (by omega))
  have nx := segment_simple f 0 k (fun a b _ ha _ hb => fi a b (by omega) (by omega))
  have ny := segment_simple g 0 k (fun a b _ ha _ hb => gi a b (by omega) (by omega))
  rw [root] at py ny
  have ep : (segment f 0 k).foldl (fun _ v => v) (f 0) =
      (segment g 0 k).foldl (fun _ v => v) (f 0) := by
    calc
      _ = f (0+k) := segment_endpoint f 0 k
      _ = g (0+k) := by
        change f (0+k) = f (2*k-(0+k))
        congr 1
        omega
      _ = _ := by simpa only [root] using (segment_endpoint g 0 k).symm
  have e := no_short_simple_arms step inv start (f 0) shift comm root' height uniq
    (segment f 0 k) (segment g 0 k) (by simp) (by simpa) px py nx ny ep
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  have he : f 1 = g 1 := (List.cons.inj e).1
  have he' : 1 = 2*(l+1)-1 := fi _ _ (by omega) (by omega) he
  omega

#print axioms no_short_even_cycle
end Haar319.GraphBridge
