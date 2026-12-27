import HasseOrderFilter
import HasseExecutableCount

/-! Core orders by enumeration. Read a tuple of `h` indices below `h` as
a list of entries of a duplicate-free list `cs` of length `h`. The
tuples without violations of `lessAt cs` name exactly the orderings of
`cs` in which no later entry is below an earlier one, and each such
ordering is named in exactly one round of a sweep. On stacks the sweep
runs its body once for every such ordering, given a comparison oracle. -/
namespace HasseCounting.Stack.Odometer

section Pick

variable {V : Type*}

/-- The entries of `cs` named by a tuple of indices. -/
def pick (cs : List V) (w : List ℕ) : List V := w.filterMap (cs[·]?)

theorem pick_cons (cs : List V) (d : ℕ) (w : List ℕ) (hd : d < cs.length) :
    pick cs (d :: w) = cs[d] :: pick cs w := by
  simp [pick,List.getElem?_eq_getElem hd]

theorem length_pick (cs : List V) {w : List ℕ} (hw : ∀ d ∈ w, d < cs.length) :
    (pick cs w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [pick_cons cs d w (hw d (by simp)),List.length_cons,List.length_cons,
      ih (fun e he => hw e (by simp [he]))]

theorem pick_injective (cs : List V) (hcs : cs.Nodup) {w w' : List ℕ}
    (hw : ∀ d ∈ w, d < cs.length) (hw' : ∀ d ∈ w', d < cs.length)
    (h : pick cs w = pick cs w') : w = w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons d w' =>
      rw [pick_cons cs d w' (hw' d (by simp))] at h
      simp [pick] at h
  | cons d w ih =>
    cases w' with
    | nil =>
      rw [pick_cons cs d w (hw d (by simp))] at h
      simp [pick] at h
    | cons d' w' =>
      rw [pick_cons cs d w (hw d (by simp)),pick_cons cs d' w' (hw' d' (by simp))] at h
      obtain ⟨h1,h2⟩ := List.cons.inj h
      have e : d = d' := by
        have := (List.Nodup.getElem?_inj (hw d (by simp)) hcs (j := d')).mp
        apply this
        rw [List.getElem?_eq_getElem (hw d (by simp)),List.getElem?_eq_getElem (hw' d' (by simp)),h1]
      rw [e,ih (fun e he => hw e (by simp [he])) (fun e he => hw' e (by simp [he])) h2]

theorem pick_nodup (cs : List V) (hcs : cs.Nodup) {w : List ℕ} (hw : w.Nodup) :
    (pick cs w).Nodup := by
  refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) hw
  have hb : cs[a]? = some b := ha
  have hb' : cs[a']? = some b := ha'
  have hl : a < cs.length := (List.getElem?_eq_some_iff.mp hb).1
  exact (List.Nodup.getElem?_inj hl hcs).mp (hb.trans hb'.symm)

theorem pick_perm [DecidableEq V] (cs : List V) (hcs : cs.Nodup) {w : List ℕ} (hw : w.Nodup)
    (hlt : ∀ d ∈ w, d < cs.length) (hl : w.length = cs.length) : (pick cs w).Perm cs := by
  have nd := pick_nodup cs hcs hw
  refine List.perm_of_nodup_nodup_toFinset_eq nd hcs ?_
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · rw [List.mem_toFinset] at hv ⊢
    obtain ⟨d,-,hd⟩ := List.mem_filterMap.mp hv
    exact List.mem_of_getElem? hd
  · rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup hcs,length_pick cs hlt,hl]

theorem pick_idxOf [DecidableEq V] (cs : List V) {c : List V} (hc : ∀ v ∈ c, v ∈ cs) :
    pick cs (c.map (cs.idxOf ·)) = c := by
  rw [pick,List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := c)]
  exact List.filterMap_congr fun v hv => List.getElem?_idxOf (hc v hv)

end Pick

section Orders

variable {V : Type*} [LT V] [DecidableLT V]

/-- Whether the entry of `cs` at index `x` is below the entry at index `y`. -/
def lessAt (cs : List V) (x y : ℕ) : Bool :=
  match cs[x]?, cs[y]? with
  | some a, some b => decide (a < b)
  | _, _ => false

theorem pick_pairwise (cs : List V) {w : List ℕ}
    (h : w.Pairwise (fun y x => lessAt cs x y = false)) :
    (pick cs w).Pairwise (fun a b => ¬ b < a) := by
  refine List.pairwise_filterMap.mpr (h.imp fun {y x} hyx b hb b' hb' => ?_)
  have : lessAt cs x y = decide (b' < b) := by simp [lessAt,hb,hb']
  rw [this] at hyx
  simpa using hyx

theorem violations_idxOf [DecidableEq V] (cs : List V) {c : List V} (hc : ∀ v ∈ c, v ∈ cs)
    (nd : c.Nodup) (hp : c.Pairwise (fun a b => ¬ b < a)) :
    violations (lessAt cs) [] (c.map (cs.idxOf ·)) = 0 := by
  rw [violations_nil,List.pairwise_map]
  refine (List.Pairwise.and nd hp).imp_of_mem ?_
  intro a b ha hb ⟨hne,hlt⟩
  refine ⟨fun e => hne ((List.idxOf_inj (hc b hb)).mp e).symm,?_⟩
  have : lessAt cs (cs.idxOf b) (cs.idxOf a) = decide (b < a) := by
    simp [lessAt,List.getElem?_idxOf (hc b hb),List.getElem?_idxOf (hc a ha)]
  rw [this]
  simpa using hlt

/-- Summing over the rounds whose tuple has no violation is summing over the
orderings of `cs` in which no later entry is below an earlier one. -/
theorem sum_orders [DecidableEq V] {α : Type*} [AddCommMonoid α] (cs : List V) (hcs : cs.Nodup)
    (f : List V → α) :
    ∑ j ∈ Finset.range (cs.length^cs.length),
      (if violations (lessAt cs) [] (unrank cs.length cs.length (cs.length^cs.length-1-j)) = 0
        then f (pick cs (unrank cs.length cs.length (cs.length^cs.length-1-j))) else 0) =
      ∑ c ∈ cs.permutations.toFinset.filter (fun l => l.Pairwise (fun a b => ¬ b < a)), f c := by
  have hb : 0 < cs.length^cs.length := by
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · rw [h]; simp
    · exact pow_pos h _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => pick cs (unrank cs.length cs.length (cs.length^cs.length-1-j)))
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter,violations_nil] at hj
    have hlt := unrank_lt_of_pow hb (cs.length^cs.length-1-j)
    have nd : (unrank cs.length cs.length (cs.length^cs.length-1-j)).Nodup :=
      hj.2.imp fun h => h.1.symm
    rw [Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨pick_perm cs hcs nd hlt (length_unrank _ _ _),
      pick_pairwise cs (hj.2.imp fun h => h.2)⟩
  · intro j hj j' hj' e
    rw [Finset.mem_filter,Finset.mem_range] at hj hj'
    exact visits_injective hj.1 hj'.1 (pick_injective cs hcs (unrank_lt_of_pow hb _) (unrank_lt_of_pow hb _) e)
  · intro c hc
    rw [Finset.mem_filter,List.mem_toFinset,List.mem_permutations] at hc
    have hmem : ∀ v ∈ c, v ∈ cs := fun v hv => hc.1.subset hv
    have nd : c.Nodup := hc.1.nodup_iff.mpr hcs
    have hd : Digits cs.length cs.length (c.map (cs.idxOf ·)) := by
      refine ⟨by rw [List.length_map,hc.1.length_eq],fun d hd => ?_⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
      exact List.idxOf_lt_length_of_mem (hmem v hv)
    obtain ⟨j,hj,e⟩ := (visits hb _).mp hd
    refine ⟨j,?_,?_⟩
    · rw [Finset.mem_filter,Finset.mem_range,e]
      exact ⟨hj,violations_idxOf cs hmem nd hc.2⟩
    · rw [e,pick_idxOf cs hmem]
  · intro j _
    rfl

end Orders

/-! ### The evaluator's order loop -/

theorem core_nodup (I : HasseVertexCoverFPT.Input) : (Exec.core I).Nodup :=
  (Exec.core_perm I).nodup_iff.mpr (Finset.nodup_toList _)

/-- The evaluator's sum over the core orders is a sum over the rounds of a sweep
over the index tuples of the core. -/
theorem total_rounds (I : HasseVertexCoverFPT.Input) :
    Exec.total I = ∑ j ∈ Finset.range ((Exec.core I).length^(Exec.core I).length),
      (if violations (lessAt (Exec.core I)) [] (unrank (Exec.core I).length (Exec.core I).length
          ((Exec.core I).length^(Exec.core I).length-1-j)) = 0
        then Exec.fixed (pick (Exec.core I) (unrank (Exec.core I).length (Exec.core I).length
          ((Exec.core I).length^(Exec.core I).length-1-j))) else 0) := by
  rw [sum_orders (Exec.core I) (core_nodup I) Exec.fixed]
  rfl

/-! ### The order sweep on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Run `p` once for every tuple of `m` indices below `b` without violations of
the relation computed by the oracle `Q`. -/
def orderSweep (D E B T F P P' X Y X' Y' R Bad : K) (Q p : Flow K) : Flow K :=
  sweep D E B T F (ordered D P P' X Y T X' Y' R Bad Q p)

/-- Count the tests and borrow chain on every tuple. Only a tuple without
violations incurs its payload cost. -/
def orderSweepTicks (b m : ℕ) (rel : ℕ → ℕ → Bool) (cq : ℕ → ℕ → ℕ) (cp : List ℕ → ℕ) :=
  (∑ j ∈ Finset.range (b^m),
    let w := unrank b m (b^m-1-j)
    orderedTicks rel cq w (cp w) + decrementTicks b w + 1) + 1

theorem orderSweepTicks_le {b m cqMax cpMax : ℕ} {rel : ℕ → ℕ → Bool}
    {cq : ℕ → ℕ → ℕ} {cp : List ℕ → ℕ} (hb : 0 < b^m)
    (leQ : ∀ x y, x < b → y < b → cq x y ≤ cqMax)
    (leP : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, d < b) → cp w ≤ cpMax) :
    orderSweepTicks b m rel cq cp ≤
      b^m*((m*(5*b+12+m*(10*b+cqMax+19))+1+(m*(2*b+4)+1)+(cpMax+2+2*m*m))+
        m*(2*b+6)+5)+1 := by
  let cap := (m*(5*b+12+m*(10*b+cqMax+19))+1+(m*(2*b+4)+1)+(cpMax+2+2*m*m))+
    m*(2*b+6)+5
  have bound : (∑ j ∈ Finset.range (b^m),
      let w := unrank b m (b^m-1-j)
      orderedTicks rel cq w (cp w) + decrementTicks b w + 1) ≤
      ∑ _j ∈ Finset.range (b^m), cap := by
    refine Finset.sum_le_sum fun j _ => ?_
    let w := unrank b m (b^m-1-j)
    have hw : ∀ d ∈ w, d < b := unrank_lt_of_pow hb _
    have len : w.length = m := length_unrank _ _ _
    have price := (orderedTicks_mono (rel := rel) (cq := cq) (w := w)
      (leP w len hw)).trans (orderedTicks_le hw leQ)
    have dec := decrementTicks_le b w
    rw [len] at price dec
    change orderedTicks rel cq w (cp w) + decrementTicks b w + 1 ≤ cap
    unfold cap
    omega
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  exact Nat.add_le_add_right bound 1

theorem orderSweep_exact {D E B T F P P' X Y X' Y' R Bad : K}
    (h : [D,E,B,T,F,P,P',X,Y,X',Y',R,Bad].Nodup) {Q p : Flow K} {rel : ℕ → ℕ → Bool}
    {Ok : Store K → Prop} {cq : ℕ → ℕ → ℕ} {cp : List ℕ → ℕ} {b m : ℕ} (hb : 0 < b^m)
    (hQ : ExactOracle Q X Y R rel Ok b cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = [])
    (hP : ∀ j ≤ b^m, G j P = []) (hP' : ∀ j ≤ b^m, G j P' = [])
    (hX : ∀ j ≤ b^m, G j X = []) (hY : ∀ j ≤ b^m, G j Y = [])
    (hX' : ∀ j ≤ b^m, G j X' = []) (hY' : ∀ j ≤ b^m, G j Y' = [])
    (hBad : ∀ j ≤ b^m, G j Bad = []) (hOk : ∀ j < b^m, Ok (G j))
    (body : ∀ j < b^m, violations rel ([] : List ℕ) (unrank b m (b^m-1-j)) = 0 →
      Runs p (G j) ((G (j+1))[D ↦ G j D]) (cp (unrank b m (b^m-1-j))))
    (skip : ∀ j < b^m, violations rel ([] : List ℕ) (unrank b m (b^m-1-j)) ≠ 0 →
      (G (j+1))[D ↦ G j D] = G j) :
    Runs (orderSweep D E B T F P P' X Y X' Y' R Bad Q p) (G 0) (G (b^m))
      (orderSweepTicks b m rel cq cp) := by
  have h' := h
  nodup_ne h'
  obtain ⟨states, init, go, decStep, stop⟩ := sweep_control_exact
    (D := D) (E := E) (B := B) (T := T) (F := F)
    ⟨by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption,by assumption⟩ hb G hD hDN hE hB hT hF
  rw [← init]
  refine Runs.loop_of (c := running F)
    (p := .seq (ordered D P P' X Y T X' Y' R Bad Q p) (decrement D E B T F))
    (b^m) states G (fun j =>
      let w := unrank b m (b^m-1-j)
      orderedTicks rel cq w (cp w) + decrementTicks b w) go ?_ stop
  intro j hj
  have hl : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup := by nodup_intro
  have r := ordered_exact hl hQ hS (unrank b m (b^m-1-j))
    (unrank_lt_of_pow hb _) (s := G j) (t := (G (j+1))[D ↦ G j D])
    (hD j hj) (hP j hj.le) (hP' j hj.le) (hX j hj.le) (hY j hj.le)
    (hT j hj.le) (hX' j hj.le) (hY' j hj.le) (hBad j hj.le) (hOk j hj) (body j hj) (skip j hj)
    (by simp [*, hBad (j+1) hj])
  exact r.seq (decStep j hj)

theorem orderSweep_runs {D E B T F P P' X Y X' Y' R Bad : K}
    (h : [D,E,B,T,F,P,P',X,Y,X',Y',R,Bad].Nodup) {Q p : Flow K} {rel : ℕ → ℕ → Bool}
    {Ok : Store K → Prop} {cq cp b m : ℕ} (hb : 0 < b^m)
    (hQ : Oracle Q X Y R rel Ok b cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = [])
    (hP : ∀ j ≤ b^m, G j P = []) (hP' : ∀ j ≤ b^m, G j P' = [])
    (hX : ∀ j ≤ b^m, G j X = []) (hY : ∀ j ≤ b^m, G j Y = [])
    (hX' : ∀ j ≤ b^m, G j X' = []) (hY' : ∀ j ≤ b^m, G j Y' = [])
    (hBad : ∀ j ≤ b^m, G j Bad = []) (hOk : ∀ j < b^m, Ok (G j))
    (body : ∀ j < b^m, violations rel ([] : List ℕ) (unrank b m (b^m-1-j)) = 0 →
      RunsLE p (G j) ((G (j+1))[D ↦ G j D]) cp)
    (skip : ∀ j < b^m, violations rel ([] : List ℕ) (unrank b m (b^m-1-j)) ≠ 0 →
      (G (j+1))[D ↦ G j D] = G j) :
    RunsLE (orderSweep D E B T F P P' X Y X' Y' R Bad Q p) (G 0) (G (b^m))
      (b^m*((m*(5*b+12+m*(10*b+cq+19))+1+(m*(2*b+4)+1)+(cp+2+2*m*m))+
        m*(2*b+6)+5)+1) := by
  have h' := h
  nodup_ne h'
  refine sweep_runs ⟨by assumption,by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption⟩ hb G hD hDN hE hB hT hF
    fun j hj => ?_
  have hl : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup := by nodup_intro
  have r := ordered_runs hl hQ hS (unrank b m (b^m-1-j))
    (fun d hd => by have := unrank_lt_of_pow hb _ d hd; omega) (s := G j)
    (t := (G (j+1))[D ↦ G j D]) (hD j hj) (hP j hj.le) (hP' j hj.le) (hX j hj.le) (hY j hj.le)
    (hT j hj.le) (hX' j hj.le) (hY' j hj.le) (hBad j hj.le) (hOk j hj) (body j hj) (skip j hj)
    (by simp [*, hBad (j+1) hj])
  rw [length_unrank] at r
  exact r

end HasseCounting.Stack.Odometer
