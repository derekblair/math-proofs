import Mathproofs.Combinatorics.TournamentSignedWingAssembly
import Mathproofs.Combinatorics.TournamentStarForestQueue
import Mathproofs.Combinatorics.TournamentDiameterFourArithmetic

/-! Arc-preserving host placement in the moderate fully crossed case. -/

namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (exists_star_of_twice)
open Sumner.SignedWing (AttachmentWitness WingVertex WingArc)

variable {V K : Type*} [DecidableEq V]

/-- Exact distinct pool allocation on an arbitrary finite index set,
    assuming each pool is at least the total remaining demand. -/
theorem allocate_uniform_pools [DecidableEq K] (jobs : Finset K)
    (d : K → ℕ) (pool : K → Finset V)
    (enough : ∀ k ∈ jobs, 0 < d k → (∑ j ∈ jobs, d j) ≤ (pool k).card) :
    ∃ pick : K → Finset V,
      (∀ k ∈ jobs, pick k ⊆ pool k ∧ (pick k).card = d k) ∧
      (∀ j ∈ jobs, ∀ k ∈ jobs, j ≠ k → Disjoint (pick j) (pick k)) := by
  induction jobs using Finset.induction_on generalizing pool with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert x jobs hx ih =>
    let W := ∑ j ∈ jobs, d j
    have hsub : d x ≤ (pool x).card := by
      by_cases hp : 0 < d x
      · have h := enough x (Finset.mem_insert_self _ _) hp
        rw [Finset.sum_insert hx] at h
        omega
      · omega
    obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq hsub
    have htail : ∀ k ∈ jobs, 0 < d k → W ≤ (pool k \ S).card := by
      intro k hk hp
      have h := enough k (Finset.mem_insert_of_mem hk) hp
      rw [Finset.sum_insert hx] at h
      have hs : (pool k).card ≤ (pool k \ S).card + S.card :=
        Finset.card_le_card_sdiff_add_card
      change d x + W ≤ (pool k).card at h
      omega
    obtain ⟨R,hR,dR⟩ := ih (fun k => pool k \ S) htail
    let P (k : K) := if k = x then S else R k
    have hAvoid (k : K) (hk : k ∈ jobs) : Disjoint S (R k) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hv hw
      exact (Finset.mem_sdiff.mp ((hR k hk).1 hw)).2 hv
    refine ⟨P,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with hkx | ht
      · subst k
        simpa [P] using (show S ⊆ pool x ∧ S.card = d x from ⟨hS,cS⟩)
      · have hn : k ≠ x := fun e => hx (e ▸ ht)
        have hh := hR k ht
        refine ⟨?_,?_⟩
        · intro v hv
          have hr : v ∈ R k := by simpa [P,hn] using hv
          exact (Finset.mem_sdiff.mp (hh.1 hr)).1
        · simpa [P,hn] using hh.2
    · intro j hj k hk hn
      rcases Finset.mem_insert.mp hj with hjx | hJ
      · subst j
        rcases Finset.mem_insert.mp hk with hkx | hk'
        · subst k
          exact (hn rfl).elim
        · have hxk : k ≠ x := Ne.symm hn
          simpa [P,hxk] using hAvoid k hk'
      · have hxj : j ≠ x := fun e => hx (e ▸ hJ)
        rcases Finset.mem_insert.mp hk with hkx | hK
        · subst k
          simpa [P,hxj] using (hAvoid j hJ).symm
        · have hxk : k ≠ x := fun e => hx (e ▸ hK)
          simpa [P,hxj,hxk] using dR j hJ k hK hn

abbrev CrossCore (a b : ℕ) := Option (Fin a ⊕ Fin b)

inductive CrossArc (a b : ℕ) : CrossCore a b → CrossCore a b → Prop where
  | source (j : Fin a) : CrossArc a b (some (.inl j)) none
  | sink (k : Fin b) : CrossArc a b none (some (.inr k))

def crossIn {a b : ℕ} (x : Fin b → ℕ) : CrossCore a b → ℕ
  | some (.inr k) => x k
  | _ => 0

def crossOut {a b : ℕ} (y : Fin a → ℕ) : CrossCore a b → ℕ
  | some (.inl j) => y j
  | _ => 0

variable (A : V → V → Prop) [DecidableRel A]

/-- For a vertex outside the target class, the outdegree cap bounds
    the number of class seats that are not available as predecessors. -/
theorem cross_in_quota (T : Tournament A) (host H : Finset V) {c : V} (a : ℕ)
    (hH : H ⊆ host) (hc : c ∉ H)
    (quota : a + (outPool A host c).card ≤ H.card) :
    a ≤ (inPool A H c).card := by
  let P := outPool A host c
  have hs : H \ P ⊆ inPool A H c := by
    intro z hz
    have hh := Finset.mem_sdiff.mp hz
    have hne : z ≠ c := fun e => hc (e ▸ hh.1)
    rcases T.complete hne with hin | hout
    · exact Finset.mem_filter.mpr ⟨hh.1,hin⟩
    · exact (hh.2 (Finset.mem_filter.mpr ⟨hH hh.1,hout⟩)).elim
  have hc' : H.card ≤ (H \ P).card + P.card := Finset.card_le_card_sdiff_add_card
  have hcard := Finset.card_le_card hs
  change a + P.card ≤ H.card at quota
  omega

theorem cross_out_quota (T : Tournament A) (host L : Finset V) {c : V} (b : ℕ)
    (hL : L ⊆ host) (hc : c ∉ L)
    (quota : b + (inPool A host c).card ≤ L.card) :
    b ≤ (outPool A L c).card := by
  let P := inPool A host c
  have hs : L \ P ⊆ outPool A L c := by
    intro z hz
    have hh := Finset.mem_sdiff.mp hz
    have hne : z ≠ c := fun e => hc (e ▸ hh.1)
    rcases T.complete hne with hin | hout
    · exact (hh.2 (Finset.mem_filter.mpr ⟨hL hh.1,hin⟩)).elim
    · exact Finset.mem_filter.mpr ⟨hh.1,hout⟩
  have hc' : L.card ≤ (L \ P).card + P.card := Finset.card_le_card_sdiff_add_card
  have hcard := Finset.card_le_card hs
  change b + P.card ≤ L.card at quota
  omega

/-- Choose the center and both disjoint arm sets in the actual host.
    The moderate class-size and crossing quotas are hypotheses; no
    arm or center placement is supplied to the theorem. -/
theorem moderate_core_seats (T : Tournament A) (host L H : Finset V) (a b PX PY : ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (Lhost : L ⊆ host) (Hhost : H ⊆ host) (split : Disjoint L H)
    (lSize : 2*b ≤ L.card) (hSize : 2*a ≤ H.card)
    (lCap : ∀ c ∈ L, (outPool A host c).card < PX)
    (hCap : ∀ c ∈ H, (inPool A host c).card < PY)
    (crossQuota : (PX+a-1 ≤ H.card) ∨ (PY+b-1 ≤ L.card)) :
    ∃ c ∈ host, ∃ S Q : Finset V, S.card = a ∧ Q.card = b ∧
      S ⊆ H ∧ Q ⊆ L ∧ c ∉ S ∧ c ∉ Q ∧
      (∀ s ∈ S, A s c) ∧ (∀ q ∈ Q, A c q) := by
  rcases crossQuota with crossH | crossL
  · obtain ⟨W⟩ := exists_star_of_twice A T true L b hb lSize
    have ch : W.center ∉ H := Finset.disjoint_left.mp split W.center_in
    have hq : a + (outPool A host W.center).card ≤ H.card := by
      have hc := lCap W.center W.center_in
      omega
    obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq
      (cross_in_quota A T host H a Hhost ch hq)
    have sH : S ⊆ H := fun z hz => (Finset.mem_filter.mp (hS hz)).1
    exact ⟨W.center,Lhost W.center_in,S,W.leaves,cS,W.leaf_count,sH,W.leaves_in,
      fun h => ch (sH h),W.center_not_leaf,
      fun z hz => (Finset.mem_filter.mp (hS hz)).2,W.edges⟩
  · obtain ⟨W⟩ := exists_star_of_twice A T false H a ha hSize
    have cl : W.center ∉ L := Finset.disjoint_left.mp split.symm W.center_in
    have hq : b + (inPool A host W.center).card ≤ L.card := by
      have hc := hCap W.center W.center_in
      omega
    obtain ⟨Q,hQ,cQ⟩ := Finset.exists_subset_card_eq
      (cross_out_quota A T host L b Lhost cl hq)
    have qL : Q ⊆ L := fun z hz => (Finset.mem_filter.mp (hQ hz)).1
    exact ⟨W.center,Hhost W.center_in,W.leaves,Q,W.leaf_count,cQ,W.leaves_in,qL,
      W.center_not_leaf,fun h => cl (qL h),W.edges,
      fun z hz => (Finset.mem_filter.mp (hQ hz)).2⟩

private theorem pool_loss_self (P C : Finset V) {z : V}
    (hc : z ∈ C) (hp : z ∉ P) :
    P.card ≤ (P \ C).card + (C.card - 1) := by
  have he : P \ C.erase z = P \ C := by
    ext w
    by_cases h : w = z
    · subst w
      simp [Finset.mem_sdiff,hp]
    · simp [Finset.mem_sdiff,Finset.mem_erase,h]
  have h : P.card ≤ (P \ C.erase z).card + (C.erase z).card :=
    Finset.card_le_card_sdiff_add_card
  rwa [he,Finset.card_erase_of_mem hc] at h

/-- Realize all leaf bundles simultaneously after placing a bare fully
    crossed core. The leaves of the two signs are allowed to compete
    for the same host seats, and are allocated in one common queue. -/
theorem fill_crossed_core (T : Tournament A) (host : Finset V) (a b : ℕ)
    (x : Fin b → ℕ) (y : Fin a → ℕ) (c : V) (S Q : Finset V)
    (hc : c ∈ host) (sHost : S ⊆ host) (qHost : Q ⊆ host)
    (cs : S.card = a) (cq : Q.card = b) (dq : Disjoint S Q)
    (cS : c ∉ S) (cQ : c ∉ Q)
    (es : ∀ z ∈ S, A z c) (eq : ∀ z ∈ Q, A c z)
    (sDegree : ∀ z ∈ S,
      (∑ k : Fin b, x k) + (∑ j : Fin a, y j) + (a+b) ≤ (outPool A host z).card)
    (qDegree : ∀ z ∈ Q,
      (∑ k : Fin b, x k) + (∑ j : Fin a, y j) + (a+b) ≤ (inPool A host z).card) :
    Nonempty (AttachmentWitness A (CrossArc a b) host (crossIn x) (crossOut y)) := by
  classical
  let SI := (Finset.equivFinOfCardEq cs).symm
  let QI := (Finset.equivFinOfCardEq cq).symm
  let g : CrossCore a b → V
    | none => c
    | some (.inl j) => (SI j).val
    | some (.inr k) => (QI k).val
  have gi : Function.Injective g := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        cases v with
        | inl j =>
          change c = (SI j).val at h
          exact (cS (h.symm ▸ (SI j).property)).elim
        | inr k =>
          change c = (QI k).val at h
          exact (cQ (h.symm ▸ (QI k).property)).elim
    | some u =>
      cases v with
      | none =>
        cases u with
        | inl j =>
          change (SI j).val = c at h
          exact (cS (h ▸ (SI j).property)).elim
        | inr k =>
          change (QI k).val = c at h
          exact (cQ (h ▸ (QI k).property)).elim
      | some v =>
        cases u with
        | inl j =>
          cases v with
          | inl k =>
            have h' : j = k := SI.injective (Subtype.ext h)
            subst k
            rfl
          | inr k =>
            change (SI j).val = (QI k).val at h
            exact (Finset.disjoint_left.mp dq (SI j).property (h.symm ▸ (QI k).property)).elim
        | inr j =>
          cases v with
          | inl k =>
            change (QI j).val = (SI k).val at h
            exact (Finset.disjoint_left.mp dq (SI k).property (h ▸ (QI j).property)).elim
          | inr k =>
            have h' : j = k := QI.injective (Subtype.ext h)
            subst k
            rfl
  let f : CrossCore a b ↪ V := ⟨g,gi⟩
  have inHost (k : CrossCore a b) : f k ∈ host := by
    cases k with
    | none => exact hc
    | some k =>
      cases k with
      | inl j => exact sHost (SI j).property
      | inr j => exact qHost (QI j).property
  let C := insert c (S ∪ Q)
  have cn : c ∉ S ∪ Q := by simp [cS,cQ]
  have cC : C.card = a+b+1 := by
    change (insert c (S ∪ Q)).card = a+b+1
    rw [Finset.card_insert_of_notMem cn,Finset.card_union_of_disjoint dq,cs,cq]
  have inCore (k : CrossCore a b) : f k ∈ C := by
    cases k with
    | none => exact Finset.mem_insert_self _ _
    | some k =>
      cases k with
      | inl j => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (SI j).property))
      | inr j => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (QI j).property))
  have eCore (j k : CrossCore a b) (h : CrossArc a b j k) : A (f j) (f k) := by
    cases h with
    | source j => exact es _ (SI j).property
    | sink k => exact eq _ (QI k).property
  let din : CrossCore a b → ℕ := crossIn x
  let dout : CrossCore a b → ℕ := crossOut y
  let d (k : CrossCore a b) := din k + dout k
  let base (k : CrossCore a b) := if 0 < din k then inPool A host (f k) else outPool A host (f k)
  let pool (k : CrossCore a b) := base k \ C
  have sumd : (∑ k : CrossCore a b, d k) = (∑ k : Fin b, x k) + (∑ j : Fin a, y j) := by
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp [d,din,dout,crossIn,crossOut,Nat.add_comm]
  have baseLarge (k : CrossCore a b) (hk : 0 < d k) :
      (∑ j : CrossCore a b, d j) + (a+b) ≤ (base k).card := by
    rw [sumd]
    cases k with
    | none => simp [d,din,dout,crossIn,crossOut] at hk
    | some k =>
      cases k with
      | inl j =>
        simpa [base,din,crossIn,f,g] using sDegree _ (SI j).property
      | inr j =>
        have hp : 0 < x j := by simpa [d,din,dout,crossIn,crossOut] using hk
        simpa [base,din,crossIn,hp,f,g] using qDegree _ (QI j).property
  have baseSelf (k : CrossCore a b) : f k ∉ base k := by
    intro hk
    by_cases hh : 0 < din k
    · have hm : f k ∈ inPool A host (f k) := by simpa [base,hh] using hk
      exact T.irrefl (f k) (Finset.mem_filter.mp hm).2
    · have hm : f k ∈ outPool A host (f k) := by simpa [base,hh] using hk
      exact T.irrefl (f k) (Finset.mem_filter.mp hm).2
  have room : ∀ k ∈ (Finset.univ : Finset (CrossCore a b)), 0 < d k →
      (∑ j : CrossCore a b, d j) ≤ (pool k).card := by
    intro k _ hk
    have h := baseLarge k hk
    have hp := pool_loss_self (base k) C (inCore k) (baseSelf k)
    change (base k).card ≤ (pool k).card + (C.card-1) at hp
    omega
  obtain ⟨P,hP,hdis⟩ := allocate_uniform_pools Finset.univ d pool room
  have picked (k : CrossCore a b) : P k ⊆ pool k ∧ (P k).card = d k :=
    hP k (Finset.mem_univ k)
  have disj : Pairwise (fun j k => Disjoint (P j) (P k)) :=
    fun {j k} hn => hdis j (Finset.mem_univ _) k (Finset.mem_univ _) hn
  have oneSign (k : CrossCore a b) : din k = 0 ∨ dout k = 0 := by
    cases k with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | inl _ => exact Or.inl rfl
      | inr _ => exact Or.inr rfl
  let I (k : CrossCore a b) := if 0 < din k then P k else ∅
  let O (k : CrossCore a b) := if 0 < dout k then P k else ∅
  have iSub (k : CrossCore a b) : I k ⊆ P k := by
    by_cases h : 0 < din k <;> simp [I,h]
  have oSub (k : CrossCore a b) : O k ⊆ P k := by
    by_cases h : 0 < dout k <;> simp [O,h]
  have iCard (k : CrossCore a b) : (I k).card = din k := by
    by_cases h : 0 < din k
    · have hz : dout k = 0 := (oneSign k).resolve_left (by omega)
      simp [I,h,(picked k).2,d,hz]
    · have hz : din k = 0 := by omega
      simp [I,h,hz]
  have oCard (k : CrossCore a b) : (O k).card = dout k := by
    by_cases h : 0 < dout k
    · have hz : din k = 0 := (oneSign k).resolve_right (by omega)
      simp [O,h,(picked k).2,d,hz]
    · have hz : dout k = 0 := by omega
      simp [O,h,hz]
  have iCorrect (k : CrossCore a b) (z : V) (hz : z ∈ I k) : z ∈ host ∧ A z (f k) := by
    have hh : 0 < din k := by
      by_contra h
      simp [I,h] at hz
    have hm := (Finset.mem_sdiff.mp ((picked k).1 (iSub k hz))).1
    have h' : z ∈ inPool A host (f k) := by simpa [base,hh] using hm
    exact Finset.mem_filter.mp h'
  have oCorrect (k : CrossCore a b) (z : V) (hz : z ∈ O k) : z ∈ host ∧ A (f k) z := by
    have hh : 0 < dout k := by
      by_contra h
      simp [O,h] at hz
    have hd : din k = 0 := (oneSign k).resolve_right (by omega)
    have hm := (Finset.mem_sdiff.mp ((picked k).1 (oSub k hz))).1
    have h' : z ∈ outPool A host (f k) := by simpa [base,hd] using hm
    exact Finset.mem_filter.mp h'
  have coreAvoid (j k : CrossCore a b) : f j ∉ P k :=
    fun hz => (Finset.mem_sdiff.mp ((picked k).1 hz)).2 (inCore j)
  refine ⟨⟨f,I,O,inHost,eCore,iCard,oCard,iCorrect,oCorrect,?_,?_,?_,?_,?_⟩⟩
  · intro j k hn
    exact Finset.disjoint_left.mpr (fun _ hj hk =>
      Finset.disjoint_left.mp (disj hn) (iSub j hj) (iSub k hk))
  · intro j k hn
    exact Finset.disjoint_left.mpr (fun _ hj hk =>
      Finset.disjoint_left.mp (disj hn) (oSub j hj) (oSub k hk))
  · intro j k
    by_cases he : j = k
    · subst k
      rcases oneSign j with h | h
      · simp [I,h]
      · simp [O,h]
    · exact Finset.disjoint_left.mpr (fun _ hj hk =>
        Finset.disjoint_left.mp (disj he) (iSub j hj) (oSub k hk))
  · exact fun j k hz => coreAvoid j k (iSub k hz)
  · exact fun j k hz => coreAvoid j k (oSub k hz)

/-- Moderate branch integration from actual full-host scores. The branch
    assumes no queue-compatible center and the two moderate slack bounds;
    L,H, their degree estimates, and the center/arms are constructed here. -/
theorem moderate_host_embedding (T : Tournament A) (host : Finset V)
    (X Y a b u v : ℕ) (x : Fin b → ℕ) (y : Fin a → ℕ)
    (ha : 0 < a) (hb : 0 < b) (haY : a ≤ Y) (hbX : b ≤ X)
    (hx : (∑ k : Fin b, x k) = X) (hy : (∑ j : Fin a, y j) = Y)
    (size : host.card = hostOrder X Y a b)
    (hu : u ≤ Y) (hv : v ≤ X)
    (moderateU : u ≤ X + a) (moderateV : v ≤ Y + b)
    (noCenter : ∀ z ∈ host, ¬ (Y + u ≤ (inPool A host z).card ∧
      X + v ≤ (outPool A host z).card)) :
    ∃ f : WingVertex (crossIn x) (crossOut y) ↪ ↥host,
      ∀ p q, WingArc (CrossArc a b) (crossIn x) (crossOut y) p q →
        A (f p).val (f q).val := by
  let L := host.filter (fun z => (outPool A host z).card < X + v)
  let H := host.filter (fun z => (inPool A host z).card < Y + u)
  have lHost : L ⊆ host := fun _ hz => (Finset.mem_filter.mp hz).1
  have hHost : H ⊆ host := fun _ hz => (Finset.mem_filter.mp hz).1
  have lCap : ∀ z ∈ L, (outPool A host z).card < X + v :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  have hCap : ∀ z ∈ H, (inPool A host z).card < Y + u :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  have dsum (z : V) (hz : z ∈ host) :
      (inPool A host z).card + (outPool A host z).card = hostOrder X Y a b - 1 := by
    have h := Sumner.StarForest.pool_degree_partition A T host hz
    rwa [size] at h
  have split : Disjoint L H := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzL hzH
    exact low_high_disjoint X Y a b u v _ _ ha hb hu hv (dsum z (lHost hzL))
      ⟨lCap z hzL,hCap z hzH⟩
  have cover : L ∪ H = host := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · exact lHost h
      · exact hHost h
    · intro hz
      by_cases h : (outPool A host z).card < X + v
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz,h⟩))
      · have hi : (inPool A host z).card < Y + u := by
          have hn := noCenter z hz
          omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz,hi⟩))
  have count : L.card + H.card = hostOrder X Y a b := by
    rw [← Finset.card_union_of_disjoint split,cover,size]
  have in_mono (S : Finset V) (hS : S ⊆ host) (z : V) :
      (inPool A S z).card ≤ (inPool A host z).card := by
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have out_mono (S : Finset V) (hS : S ⊆ host) (z : V) :
      (outPool A S z).card ≤ (outPool A host z).card := by
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have hUpper : H.card ≤ 2*(Y+u)-1 := by
    have hbH := Sumner.StarForest.card_le_twice_add_one A T H (Y+u-1) (by
      intro z hz
      have hm := in_mono H hHost z
      have hc := hCap z hz
      omega)
    omega
  have lUpper : L.card ≤ 2*(X+v)-1 := by
    let B : V → V → Prop := fun x y => A y x
    letI : DecidableRel B := fun x y => ‹DecidableRel A› y x
    have TB : Tournament B := ⟨T.irrefl,fun h => T.asymm h,fun h => (T.complete h).symm⟩
    have hbL := Sumner.StarForest.card_le_twice_add_one B TB L (X+v-1) (by
      intro z hz
      change (outPool A L z).card ≤ X+v-1
      have hm := out_mono L lHost z
      have hc := lCap z hz
      omega)
    omega
  obtain ⟨lLower,hLower⟩ := partition_lower_bounds X Y a b u v _ _
    ha hb haY hbX count lUpper hUpper
  obtain ⟨lSize,hSize,hFloor,lFloor,quota⟩ :=
    moderate_partition X Y a b u v _ _ ha hb count lLower hLower moderateU moderateV
  obtain ⟨c,hc,S,Q,cs,cq,sH,qL,cS,cQ,es,eq⟩ :=
    moderate_core_seats A T host L H a b (X+v) (Y+u) ha hb lHost hHost split
      (by omega) (by omega) lCap hCap quota
  have dsq : Disjoint S Q := by
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    exact Finset.disjoint_left.mp split (qL h₂) (sH h₁)
  have sDegree : ∀ z ∈ S, X+Y+(a+b) ≤ (outPool A host z).card := by
    intro z hz
    have hc' := (partition_degree_floors X Y a b u v _ _ ha hb
      (dsum z (hHost (sH hz)))).2 (hCap z (sH hz))
    simp only [half,arms] at hFloor hc'
    omega
  have qDegree : ∀ z ∈ Q, X+Y+(a+b) ≤ (inPool A host z).card := by
    intro z hz
    have hc' := (partition_degree_floors X Y a b u v _ _ ha hb
      (dsum z (lHost (qL hz)))).1 (lCap z (qL hz))
    simp only [half,arms] at lFloor hc'
    omega
  obtain ⟨W⟩ := fill_crossed_core A T host a b x y c S Q hc
    (sH.trans hHost) (qL.trans lHost) cs cq dsq cS cQ es eq
    (by simpa only [hx,hy] using sDegree) (by simpa only [hx,hy] using qDegree)
  exact W.toEmbedding

#print axioms Sumner.DiameterFour.allocate_uniform_pools
#print axioms Sumner.DiameterFour.cross_in_quota
#print axioms Sumner.DiameterFour.cross_out_quota
#print axioms Sumner.DiameterFour.moderate_core_seats
#print axioms Sumner.DiameterFour.fill_crossed_core
#print axioms Sumner.DiameterFour.moderate_host_embedding

end Sumner.DiameterFour
