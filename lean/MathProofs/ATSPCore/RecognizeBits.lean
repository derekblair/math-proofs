import MathProofs.ATSPCore.Controller
import MathProofs.ATSPCore.Dispatch

/-! Correctness and cost of the depth-first mask search, for any obstruction
map that the engine reports. The generated instruction list works for every
table of given sizes. Depth and deletion budgets are parameters of the
controller. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {V I X : Type} [Fintype V] {b L m : ℕ} {a : Instance V I b}

omit [Fintype V] in
lemma emitted_spec (a : Instance V I b) (L : ℕ) {l : List V} (full : ∀ v, v ∈ l) :
    Obstructions (a.N.Admits a.w L) (emittedIn l a L) := by
  rw [show a.N.Admits a.w L = Clean (a.N.high a.w) (a.N.low a.w) L from
    funext fun S => propext (a.N.admits_iff a.w)]
  exact (witnessIn_spec _ _ _ full).1

omit [Fintype V] in
/-- The greedy witness has at most `L+2` labels. -/
lemma emitted_card (a : Instance V I b) (L : ℕ) {l : List V} (full : ∀ v, v ∈ l)
    (S : Finset V) : (emittedIn l a L S).card ≤ L+2 := (witnessIn_spec _ _ _ full).2 S

variable {c : Net (X ⊕ V) V} {x : X → Bool} {bad : Finset V → Finset V}
  {good : Finset V → Prop}

theorem traverse_found (o : Emit.Order V) (h : Serves c x bad) (spec : Obstructions good bad)
    {S : Finset V} {u : Mask V}
    (e : (traverse o c x m (vector S)).value = some u) :
    ∃ U, u = vector U ∧ Fits good S m U := by
  induction m generalizing S with
  | zero =>
    rw [traverse,node_value x h] at e
    split at e
    next ok => exact ⟨S,(Option.some.inj e).symm,Subset.rfl,le_rfl,(spec.detect _).mp ok⟩
    contradiction
  | succ m ih =>
    rw [traverse,node_value x h] at e
    split at e
    next ok => exact ⟨S,(Option.some.inj e).symm,Subset.rfl,by omega,(spec.detect _).mp ok⟩
    obtain ⟨v,_,hv,eq⟩ := scan_some e
    rw [drop_vector] at eq
    obtain ⟨U,r,sub,size,good⟩ := ih eq
    have mem : v ∈ bad S := by simpa [vector] using hv
    have := card_erase_add_one (spec.inside S mem)
    exact ⟨U,r,sub.trans (erase_subset ..),by omega,good⟩

theorem traverse_rejected (o : Emit.Order V) (h : Serves c x bad) (spec : Obstructions good bad)
    {S : Finset V} :
    (traverse o c x m (vector S)).value = none ↔
      ¬ ∃ U, Fits good S m U := by
  constructor
  · rintro e ⟨U,sub,size,good⟩
    induction m generalizing S with
    | zero =>
      have eq := eq_of_subset_of_card_le sub (by omega)
      subst S
      rw [traverse,node_value x h,ite_eq_left ((spec.detect _).mpr good)] at e
      contradiction
    | succ m ih =>
      rw [traverse,node_value x h] at e
      split at e
      · contradiction
      next obst =>
        obtain ⟨v,hv,hout⟩ := spec.hit S obst U sub good
        have eq := scan_none e v (o.full v) (by simpa [vector] using hv)
        rw [drop_vector] at eq
        have ss : U ⊆ S.erase v := fun x hx =>
          mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hout,sub hx⟩
        have := card_erase_add_one (spec.inside S hv)
        exact ih eq ss (by omega)
  intro no
  cases e : (traverse o c x m (vector S)).value with
  | none => rfl
  | some u =>
    obtain ⟨U,_,g⟩ := traverse_found o h spec e
    exact (no ⟨U,g⟩).elim

lemma capped_fit (a : Instance V I b) (L m : ℕ) (S U : Finset V) :
    Fits (a.N.Admits a.w (cap V L)) S (min m (Fintype.card V)) U ↔
      Fits (a.N.Admits a.w L) S m U := by
  rw [Fits,Fits,clamp_admits]
  have := card_le_univ S
  exact and_congr_right fun _ => and_congr_left fun _ => by omega

/-- Capping the budget at the number of labels costs nothing on the full set. -/
lemma fits_univ_min (good : Finset V → Prop) (m : ℕ) (U : Finset V) :
    Fits good univ (min m (Fintype.card V)) U ↔ Fits good univ m U := by
  rw [Fits,Fits]
  have h := card_le_univ (s := U)
  have hc := Finset.card_univ (α := V)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  omega

def searchBits (o : Emit.Order V) (c : Engine V I b) (x : Address V I b → Bool) (m : ℕ) :=
  traverse o c x (min m (Fintype.card V)) (fun _ => true)

lemma start_mask : vector (univ : Finset V) = (fun _ => true) := by ext; simp [vector]

def SearchAnswer (a : Instance V I b) (L m : ℕ) : Option (Mask V) → Prop
  | none => ¬ ∃ S, Fits (a.N.Admits a.w L) univ m S
  | some u => ∃ S, u = vector S ∧ Fits (a.N.Admits a.w L) univ m S

/-- What the search from the full set says about `good` at deletion budget `m`. -/
def AnswerOf (good : Finset V → Prop) (m : ℕ) : Option (Mask V) → Prop
  | none => ¬ ∃ S, Fits good univ m S
  | some u => ∃ S, u = vector S ∧ Fits good univ m S

/-- The search from the full set: a retained set that satisfies `target`
within the budget `m`, or proof that there is none. `cap` moves the capped
budget of the full set to the uncapped one. -/
theorem search_answer_of (o : Emit.Order V) (h : Serves c x bad) (spec : Obstructions good bad)
    {target : Finset V → Prop} (m : ℕ)
    (cap : ∀ U, Fits good univ (min m (Fintype.card V)) U ↔ Fits target univ m U) :
    AnswerOf target m (traverse o c x (min m (Fintype.card V)) (fun _ => true)).value := by
  rw [← start_mask]
  cases e : (traverse o c x (min m (Fintype.card V)) (vector univ)).value with
  | none =>
    rintro ⟨S,fit⟩
    exact (traverse_rejected o h spec).mp e ⟨S,(cap S).mpr fit⟩
  | some u =>
    obtain ⟨S,r,fit⟩ := traverse_found o h spec e
    exact ⟨S,r,(cap S).mp fit⟩

theorem search_answer (o : Emit.Order V) {c : Engine V I b} (h : Implements c a (cap V L))
    (m : ℕ) : SearchAnswer a L m (searchBits o c (fields a) m).value := by
  obtain ⟨l,full,h⟩ := h
  exact search_answer_of o h.serves (emitted_spec a (cap V L) full) m (fun U => capped_fit a L m univ U)

variable [Fintype I]

/-- The generated engine returns the greedy witness for the deletion order of `Enum`. -/
theorem oracle_implements [Emit.Enum V] [Emit.Enum I] [DecidableEq V] (a : Instance V I b)
    (L : ℕ) : Implements (oracleNet V I b L) a L :=
  ⟨Emit.Enum.items V,Emit.Enum.full,oracle_run a L⟩

/-- The engine generated from the gate constructions for the orders of `Enum`. -/
theorem generated_recognition [Emit.Enum V] [Emit.Enum I] [DecidableEq V] (b L : ℕ) :
    let n := Fintype.card V
    let t := cap V L
    let g := obstructionGates n (Fintype.card I) b t
    let c := oracleNet V I b t
    c.ops.length ≤ g ∧ ∀ (o : Emit.Order V) (a : Instance V I b) (m : ℕ),
      let r := searchBits o c (fields a) m
      SearchAnswer a L m r.value ∧
        r.ticks ≤ time n g t (min m n) ∧ r.peak ≤ live n g (min m n) := by
  have le := oracle_size (V := V) (I := I) b (cap V L)
  refine ⟨le,fun o a m => ⟨search_answer o (oracle_implements a _) m,?_⟩⟩
  unfold searchBits
  rw [← start_mask]
  exact traversal_bill o (oracle_implements a _) le _ _

theorem recognition_resources (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
    let n := Fintype.card V
    let t := cap V L
    let g := obstructionGates n (Fintype.card I) b t
    ∃ c : Engine V I b, c.ops.length ≤ g ∧ ∀ (o : Emit.Order V) (a : Instance V I b) (m : ℕ),
      let r := searchBits o c (fields a) m
      SearchAnswer a L m r.value ∧
        r.ticks ≤ time n g t (min m n) ∧ r.peak ≤ live n g (min m n) :=
  let _ : Emit.Enum V := ⟨Emit.Order.all V⟩
  let _ : Emit.Enum I := ⟨Emit.Order.all I⟩
  ⟨_,generated_recognition b L⟩

def subsetOf (s : Mask V) : Finset V := univ.filter fun v => s v

lemma unpack (S : Finset V) : subsetOf (vector S) = S := by ext; simp [subsetOf,vector]

def optimizeAfter (a : Instance V I b) (L : ℕ) (r : Option (Mask V)) :=
  r.bind fun s => dispatch a.N a.w (subsetOf s) L (a.N.low a.w) a.w

theorem after_search {r : Option (Mask V)} (h : SearchAnswer a L m r) :
    if ∃ S, Fits (a.N.Admits a.w L) univ m S then Answer a.w (optimizeAfter a L r)
    else optimizeAfter a L r = none := by
  cases r with
  | none =>
    split
    · exact (h (by assumption)).elim
    rfl
  | some s =>
    obtain ⟨S,rfl,fit⟩ := h
    rw [ite_eq_left (show ∃ S, Fits (a.N.Admits a.w L) univ m S from ⟨S,fit⟩)]
    have clean := (a.N.admits_iff a.w).mp fit.2.2
    simp only [optimizeAfter,Option.bind_some,unpack]
    exact dispatch_correct a.N a.w clean.2 (a.N.canonical_valid a.w clean)

end ATSPCore.Circuit
