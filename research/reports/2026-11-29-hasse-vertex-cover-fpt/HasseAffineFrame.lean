import HasseAffineTape

/-! Execute the same branch of one instruction tree several times.
For a batch of more than one step each operation must touch a fresh
stack. A single instruction needs no freshness test. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

abbrev Path (K : Type) := List (K × Fin 5)
variable {K L : Type} [DecidableEq K]

def Effect (c : Code K L) (s t : Store K) (pc : Option L) (ds : Path K) :=
  execute c s = (pc,t) ∧ actions c s = ds

def Frames (c : Code K L) (s t : Store K) (pc : Option L) (ds : Path K) (n : ℕ) : Prop :=
  ∃ row : ℕ → Store K, row 0 = s ∧ row n = t ∧
    ∀ j < n, Effect c (row j) (row (j+1)) pc ds

variable {c : Code K L} {s t : Store K} {pc : Option L} {ds : Path K}
    {n : ℕ} {k : K}

theorem Effect.single (h : Effect c s t pc ds) : Frames c s t pc ds 1 := by
  refine ⟨fun j => if j = 0 then s else t, rfl, rfl, ?_⟩
  intro j lt
  have : j = 0 := by omega
  subst j
  exact h

theorem Frames.first (h : Frames c s t pc ds 1) : Effect c s t pc ds := by
  obtain ⟨r,a,b,f⟩ := h
  rw [← a, ← b]
  exact f 0 Nat.zero_lt_one

private theorem frame (c : Code K L) (s : Store K) (v : List Bool)
    (fresh : k ∉ (actions c s).map Prod.fst) :
    execute c (Function.update s k v) =
      ((execute c s).1, Function.update (execute c s).2 k v) ∧
    actions c (Function.update s k v) = actions c s ∧ (execute c s).2 k = s k := by
  induction c generalizing s with
  | jump | halt => exact ⟨rfl,rfl,rfl⟩
  | put x b q ih =>
    simp only [actions,List.map_cons,List.mem_cons,not_or] at fresh
    obtain ⟨a,b',d⟩ := ih _ fresh.2
    simp only [execute, actions, Function.update_of_ne (Ne.symm fresh.1),
      Function.update_comm fresh.1, a, b', d, Function.update_of_ne fresh.1, and_self]
  | take x f ih =>
    simp only [actions,List.map_cons,List.mem_cons,not_or] at fresh
    obtain ⟨a,b',d⟩ := ih _ _ fresh.2
    simp only [execute, actions, Function.update_of_ne (Ne.symm fresh.1),
      Function.update_comm fresh.1, a, b', d, Function.update_of_ne fresh.1, and_self]

theorem Effect.untouched (h : Effect c s t pc ds) (fresh : k ∉ ds.map Prod.fst) :
    t k = s k := by
  have fixed := (frame c s [] (k := k) (by rw [h.2]; exact fresh)).2.2
  rw [h.1] at fixed
  exact fixed

private theorem extend (v : ℕ → List Bool) (start : v 0 = s k)
    (fresh : k ∉ ds.map Prod.fst)
    (h : Frames c (Function.update s k (v n)) t pc ds n)
    (q : Code K L) (d : Fin 5)
    (step : ∀ (u w : Store K) (j : ℕ), j < n →
      Effect c (Function.update u k (v (j+1))) w pc ds →
      Effect q (Function.update u k (v j)) w pc ((k,d) :: ds)) :
    Frames q s t pc ((k,d) :: ds) n := by
  obtain ⟨r,a,b,f⟩ := h
  have info (j : ℕ) (lt : j < n) :
      Effect c (Function.update (r j) k (v (j+1))) (Function.update (r (j+1)) k (v (j+1))) pc ds ∧
      r (j+1) k = r j k := by
    obtain ⟨eq,acts⟩ := f j lt
    have aux := frame c (r j) (v (j+1)) (k := k) (by rw [acts]; exact fresh)
    rw [eq,acts] at aux
    exact ⟨⟨aux.1,aux.2.1⟩,aux.2.2⟩
  have hold (j : ℕ) (hj : j ≤ n) : r j k = v n := by
    induction j with
    | zero => rw [a, Function.update_self]
    | succ j ih => exact (info j hj).2.trans (ih (by omega))
  refine ⟨fun j => Function.update (r j) k (v j), ?_, ?_, ?_⟩
  · simp only [a, start, Function.update_idem, Function.update_eq_self]
  · change Function.update (r n) k (v n) = t
    rw [← hold n le_rfl, Function.update_eq_self, b]
  · exact fun j lt => step _ _ j lt (info j lt).1

theorem Frames.put {b : Bool} (fresh : n = 1 ∨ k ∉ ds.map Prod.fst)
    (h : Frames c (Function.update s k (List.replicate n b ++ s k)) t pc ds n) :
    Frames (.put k b c) s t pc ((k,if b then 4 else 3) :: ds) n := by
  rcases fresh with rfl | ne
  · exact Effect.single ⟨h.first.1, congrArg ((k,if b then 4 else 3) :: ·) h.first.2⟩
  · apply extend (s := s) (k := k) (fun j => List.replicate j b ++ s k) rfl ne h
    intro u w j _ eff
    simp only [Effect, execute, actions, Function.update_self, Function.update_idem,
      List.replicate_succ, List.cons_append] at eff ⊢
    exact ⟨eff.1, congrArg ((k,if b then 4 else 3) :: ·) eff.2⟩

theorem Frames.take {f : Option Bool → Code K L} {b : Bool} {tail : List Bool}
    (fresh : n = 1 ∨ k ∉ ds.map Prod.fst) (src : s k = List.replicate n b ++ tail)
    (h : Frames (f (some b)) (Function.update s k tail) t pc ds n) :
    Frames (.take k f) s t pc ((k,popDigit (some b)) :: ds) n := by
  rcases fresh with rfl | ne
  · apply Effect.single
    simp only [Effect, execute, actions, src, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.head?_cons, List.tail_cons, h.first.1, h.first.2,
      and_self]
  · let v := fun j => List.replicate (n-j) b ++ tail
    have last : v n = tail := by simp [v]
    rw [← last] at h
    apply extend (s := s) (k := k) v (by simpa [v] using src.symm) ne h
    intro u w j lt eff
    have head : v j = b :: v (j+1) := by
      unfold v
      rw [show n-j = n-(j+1)+1 by omega, List.replicate_succ, List.cons_append]
    simp only [Effect, execute, actions, Function.update_self, head, List.head?_cons,
      List.tail_cons, Function.update_idem, eff.1, eff.2, and_self]

theorem Frames.miss {f : Option Bool → Code K L}
    (fresh : n = 1 ∨ k ∉ ds.map Prod.fst) (src : s k = [])
    (h : Frames (f none) (Function.update s k []) t pc ds n) :
    Frames (.take k f) s t pc ((k,popDigit none) :: ds) n := by
  rcases fresh with rfl | ne
  · apply Effect.single
    simp only [Effect, execute, actions, src, List.head?_nil, List.tail_nil, h.first.1,
      h.first.2, and_self]
  · apply extend (s := s) (k := k) (fun _ => []) src.symm ne h
    intro u w j _ eff
    simp only [Effect, execute, actions, Function.update_self, List.head?_nil,
      List.tail_nil, Function.update_idem, eff.1, eff.2, and_self]

end HasseCounting.Stack.Replay.Batch
