import URMStaticGroup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice URMTreewidth
variable {K V : Type} {m b t : ℕ}

def Aligned (xs : Blocks K V m) (ys : Rows K (Word m)) := xs.map Prod.fst = ys.map Prod.fst

theorem Aligned.length {xs : Blocks K V m} {ys : Rows K (Word m)} (h : Aligned xs ys) :
    xs.length = ys.length := by
  simpa using congrArg List.length (show xs.map Prod.fst = ys.map Prod.fst from h)

theorem aligned_literals (xs : Rows K (Word m)) : Aligned (V := V) (literals xs) xs := by
  simp [Aligned,literals,Function.comp_def]

theorem aligned_expand {xs : Blocks K V m} {ys : Rows K (Word m)}
    {g : K → Blocks K V m} {f : K → Rows K (Word m)} (h : Aligned xs ys)
    (step : ∀ k, Aligned (g k) (f k)) : Aligned (expand xs g) (bindRows ys f) := by
  unfold Aligned at *
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [expand,bindRows]
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨j,y⟩ := y
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨eq,tail⟩ := h
      subst j
      have rest := ih tail
      unfold expand bindRows at rest ⊢
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,rest]
      refine congrArg₂ List.append ?_ rfl
      simpa [URMChoice.extend,Function.comp_def] using step k

section Keys
variable [DecidableEq K]

theorem aligned_place (k : K) (x : Term V m) (y : Value (Word m))
    {xs : Blocks K V m} {ys : Rows K (Word m)} (h : Aligned xs ys) :
    Aligned (place k x xs) (put k y ys) := by
  unfold Aligned at *
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [place,put]
  | cons p ps ih =>
    obtain ⟨j,z⟩ := p
    cases ys with
    | nil => simp at h
    | cons q qs =>
      obtain ⟨i,w⟩ := q
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨same,tail⟩ := h
      subst i
      by_cases eq : k = j <;> simp [place,put,eq,tail,ih tail]

theorem aligned_group {xs : Blocks K V m} {ys : Rows K (Word m)} (h : Aligned xs ys) :
    Aligned (groupRows xs) (collect ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Aligned,groupRows,collect]
  | cons p ps ih =>
    obtain ⟨j,z⟩ := p
    cases ys with
    | nil => simp [Aligned] at h
    | cons q qs =>
      obtain ⟨i,w⟩ := q
      simp only [Aligned,List.map_cons,List.cons.injEq] at h
      obtain ⟨same,tail⟩ := h
      subst i
      exact aligned_place j z w (ih tail)

end Keys

/-- The reference masks are open even for edges that will later be
required or forbidden. This input is used only for sizes and wiring. -/
def unrestricted (V : Type) [Fintype V] [LinearOrder V] : Input V :=
  ⟨∅,Finset.univ,fun _ => 0⟩

theorem aligned_edge (m : ℕ) (e : Sym2 V) (x y : Fin b) (u : State b) :
    Aligned (edgeRows m e x y u) (edge (base m : Word m) x y false true 0 u) := by
  simp [Aligned,edgeRows,skipRows,takeRows,edge,finish,Function.comp_def]

variable [LinearOrder V] [Fintype V]

def reference (m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :=
  compile (base m : Word m) (schedule (unrestricted V) td f)

/-- Compare ordered lists BEFORE grouping, so the length comparison
counts repeated keys. The factors in these lists are not compared. -/
theorem align_intro (m : ℕ) (v : V) (td : NiceTD V) (f : V → Fin (t+1))
    (h : Aligned (network m td f) (table (reference m td f))) :
    Aligned (expand (network m td f) fun k => literals (introduce (f v) k))
      (incoming (reference m (.introV v td) f)) :=
  aligned_expand (f := introduce (f v)) h (fun _ => aligned_literals _)

theorem align_forget (m : ℕ) (v : V) (td : NiceTD V) (f : V → Fin (t+1))
    (h : ∀ g : V → Fin (t+1), Aligned (network m td g) (table (reference m td g))) :
    let g := restore (td.bag.erase v) f v
    Aligned (expand (network m td g) fun k => literals (forget (g v) k))
      (incoming (reference m (.forgetV v td) f)) := by
  intro g
  exact aligned_expand (f := forget (g v)) (h g) (fun _ => aligned_literals _)

theorem align_insert (m : ℕ) (u v : V) (td : NiceTD V) (f : V → Fin (t+1))
    (h : Aligned (network m td f) (table (reference m td f))) :
    Aligned (expand (network m td f) (edgeRows m s(u,v) (f u) (f v)))
      (incoming (reference m (.introE u v td) f)) := by
  have req : decide (s(u,v) ∈ (unrestricted V).required) = false := by simp [unrestricted]
  have allow : decide (s(u,v) ∈ (unrestricted V).allowed) = true := by simp [unrestricted]
  rw [reference,schedule,compile,incoming,req,allow]
  exact aligned_expand h (aligned_edge m s(u,v) (f u) (f v))

theorem align_join (m : ℕ) (l r : NiceTD V) (f : V → Fin (t+1))
    (hl : Aligned (network m l f) (table (reference m l f)))
    (hr : Aligned (network m r f) (table (reference m r f))) :
    Aligned (expand (network m l f) fun j =>
      expand (network m r f) fun k => literals (Program.join j k))
      (incoming (reference m (.join l r) f)) := by
  rw [reference,schedule,compile,incoming]
  exact aligned_expand hl (fun j => aligned_expand hr (fun k => aligned_literals _))

theorem network_aligned (m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    Aligned (network m td f) (table (reference m td f)) := by
  induction td generalizing f with
  | leaf => exact aligned_group (aligned_literals [(key (initial (t+1)),0,1)])
  | introV v c ih =>
    rw [network,table_incoming]
    exact aligned_group (align_intro m v c f (ih f))
  | forgetV v c ih =>
    rw [network,table_incoming]
    exact aligned_group (align_forget m v c f ih)
  | introE u v c ih =>
    rw [network,table_incoming]
    exact aligned_group (align_insert m u v c f (ih f))
  | join l r il ir =>
    rw [network,table_incoming]
    exact aligned_group (align_join m l r f (il f) (ir f))

theorem raw_length {td : NiceTD V} {f : V → Fin (t+1)}
    {xs : Blocks (State (t+1)) V m} (h : Aligned xs (incoming (reference m td f))) :
    xs.length ≤ attempts (t+1) :=
  h.length.le.trans (incoming_length (base m : Word m) (schedule (unrestricted V) td f))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Aligned.length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.aligned_literals
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.aligned_expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.aligned_place
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.aligned_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.aligned_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.align_intro
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.align_forget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.align_insert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.align_join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.network_aligned
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.raw_length
