import Mathlib
namespace OneChordCycle
open Finset

private theorem next_edge (n : ℕ) [NeZero n] (hn : 2 < n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i+1) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  subst n
  exact SimpleGraph.cycleGraph_adj.mpr (Or.inr
    (sub_eq_iff_eq_add.mpr (by simp [add_comm])))

/-- A one-chord graph cannot contain a cycle of length 2k if after removing
vertices with unique neighbors, one partition class has at most k−1 members.
The noncrossing edges, if any, are exactly the single exceptional pair. -/
theorem free_of_one_chord {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (B : Finset V) (small : B.card ≤ k-1)
    (core : V → Prop)
    (leaf_like : ∀ x y z, ¬ core x → G.Adj x y → G.Adj x z → y = z)
    (u v : V)
    (one : ∀ x y, core x → core y → x ∉ B → y ∉ B → G.Adj x y →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u)) :
    ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  classical
  let n := 2*k
  have hn : 2 < n := by dsimp [n]; omega
  letI : NeZero n := ⟨by omega⟩
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr cyc
  change Function.Injective f at inj
  have edge (i : Fin n) : G.Adj (f i) (f (i+1)) := hf (next_edge n hn i)
  have not_two : (1 : Fin n) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have vt : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1<n by omega)]
    simp only [Fin.val_add, vt, Fin.val_zero] at hv
    rw [Nat.mod_eq_of_lt (show 1+1<n by omega)] at hv
    omega
  have noBack (i j : Fin n) (a : i = j+1) (b : i+1 = j) : False := by
    have bb : j + ((1 : Fin n) + 1) = j + 0 := by
      rw [← add_assoc,← a,b,add_zero]
    exact not_two (add_left_cancel bb)
  have inCore (i : Fin n) : core (f i) := by
    by_contra h
    let j : Fin n := i-1
    have ji : j+1=i := sub_add_cancel i 1
    have er : G.Adj (f j) (f i) := by simpa only [ji] using edge j
    have eq := leaf_like (f i) (f (i+1)) (f j) h (edge i) er.symm
    exact noBack i j ji.symm (inj eq)
  let M : Finset (Fin n) := univ.filter fun i => f i ∈ B
  have mc : M.card ≤ k-1 := by
    have sub : M.image f ⊆ B := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    have br := card_le_card sub
    rw [card_image_of_injective _ inj] at br
    exact br.trans small
  let e : Fin n ≃ Fin n := Equiv.addRight 1
  let S := M ∪ M.map e.symm.toEmbedding
  have sc : S.card ≤ 2*(k-1) := by
    change (M ∪ M.map e.symm.toEmbedding).card ≤ 2*(k-1)
    have z := card_union_le M (M.map e.symm.toEmbedding)
    rw [card_map] at z
    omega
  let T := (univ : Finset (Fin n)) \ S
  have tc : 1 < T.card := by
    have hcard : T.card + S.card = n := by
      rw [show T = univ \ S from rfl,card_sdiff_of_subset (subset_univ S),
        card_univ,Fintype.card_fin]
      have sl : S.card ≤ n := by simpa using card_le_univ S
      omega
    change T.card + S.card = 2*k at hcard
    omega
  have pair : ∃ i ∈ T, ∃ j ∈ T, i ≠ j := by
    by_contra! h
    have cc := card_le_one.mpr h
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := pair
  have neither (t : Fin n) (ht : t ∈ T) : f t ∉ B ∧ f (t+1) ∉ B := by
    have h := (mem_sdiff.mp ht).2
    constructor
    · intro h'
      exact h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    · intro h'
      refine h (mem_union_right _ (mem_map.mpr ⟨e t,?_,e.symm_apply_apply t⟩))
      exact mem_filter.mpr ⟨mem_univ _,h'⟩
  obtain ⟨il,ir⟩ := neither i hi
  obtain ⟨jl,jr⟩ := neither j hj
  rcases one _ _ (inCore i) (inCore (i+1)) il ir (edge i) with ⟨ai,bi⟩ | ⟨ai,bi⟩ <;>
      rcases one _ _ (inCore j) (inCore (j+1)) jl jr (edge j) with ⟨aj,bj⟩ | ⟨aj,bj⟩
  · exact ij (inj (ai.trans aj.symm))
  · exact noBack i j (inj (ai.trans bj.symm)) (inj (bi.trans aj.symm))
  · exact noBack i j (inj (ai.trans bj.symm)) (inj (bi.trans aj.symm))
  · exact ij (inj (ai.trans aj.symm))

#print axioms free_of_one_chord
end OneChordCycle

namespace OneChordFamily
open Finset

abbrev Vert (k d : ℕ) := Fin d ⊕ (Fin (k-1) ⊕ (Bool × Fin (d-k)))
abbrev A {k d : ℕ} (i : Fin d) : Vert k d := .inl i
abbrev B {k d : ℕ} (i : Fin (k-1)) : Vert k d := .inr (.inl i)
abbrev L {k d : ℕ} (i : Bool) (p : Fin (d-k)) : Vert k d := .inr (.inr (i,p))

def hub {d : ℕ} (hd : 2 ≤ d) (p : Bool) : Fin d :=
  if p then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem hubs_ne {d : ℕ} (hd : 2 ≤ d) : hub hd false ≠ hub hd true := by
  intro h
  have e := congrArg Fin.val h
  simp [hub] at e

def Rel {k d : ℕ} (hd : 2 ≤ d) : Vert k d → Vert k d → Prop
  | .inl a, .inl b =>
      (a = hub hd false ∧ b = hub hd true) ∨ (a = hub hd true ∧ b = hub hd false)
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl a, .inr (.inr (p,_)) => a = hub hd p
  | .inr (.inr (p,_)), .inl a => a = hub hd p
  | .inr _, .inr _ => False

instance {k d : ℕ} (hd : 2 ≤ d) (u v : Vert k d) : Decidable (Rel hd u v) := by
  rcases u with a | (b | p) <;> rcases v with a' | (b' | p')
  all_goals try { rcases p with ⟨i,j⟩ }
  all_goals try { rcases p' with ⟨i,j⟩ }
  all_goals unfold Rel; infer_instance

def graph (k d : ℕ) (hd : 2 ≤ d) : SimpleGraph (Vert k d) where
  Adj := Rel hd
  symm := ⟨by
    intro u v h
    rcases u with a | (b | p) <;> rcases v with a' | (b' | p')
    all_goals try { rcases p with ⟨i,j⟩ }
    all_goals try { rcases p' with ⟨i,j⟩ }
    all_goals simp only [Rel] at * <;> tauto⟩
  loopless := ⟨by
    intro u h
    rcases u with a | (b | p)
    · rcases h with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact hubs_ne hd (h0.symm.trans h1)
      · exact hubs_ne hd (h1.symm.trans h0)
    · exact h
    · exact h⟩

instance (k d : ℕ) (hd : 2 ≤ d) : DecidableRel (graph k d hd).Adj :=
  fun a b => inferInstanceAs (Decidable (Rel hd a b))

def sideB (k d : ℕ) : Finset (Vert k d) :=
  (univ : Finset (Fin (k-1))).map ⟨B, fun _ _ e => Sum.inl.inj (Sum.inr.inj e)⟩

def inCore {k d : ℕ} : Vert k d → Prop
  | .inr (.inr _) => False
  | _ => True

/-- The elementary two-cut counting obstruction works in the actual
Mathlib graph, without enumerating parameter values. -/
theorem no_even_cycle (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ¬ ∃ x : Vert k d, ∃ p : (graph k d hd).Walk x x, p.IsCycle ∧ p.length = 2*k := by
  refine OneChordCycle.free_of_one_chord (graph k d hd) k hk (sideB k d) (by simp [sideB])
    inCore ?_ (A (hub hd false)) (A (hub hd true)) ?_
  · intro x y z hx xy xz
    rcases x with i | (i | ⟨p,l⟩)
    · exact (hx trivial).elim
    · exact (hx trivial).elim
    · rcases y with a | (b | l) <;> rcases z with a' | (b' | l')
      all_goals simp [graph,Rel] at xy xz
      exact congrArg (A (k := k) (d := d)) (xy.trans xz.symm)
  · intro x y cx cy bx by' h
    rcases x with a | (b | p) <;> rcases y with a' | (b' | p')
    all_goals try { exact (bx (mem_map.mpr ⟨b,mem_univ _,rfl⟩)).elim }
    all_goals try { exact (by' (mem_map.mpr ⟨b',mem_univ _,rfl⟩)).elim }
    all_goals try { exact cx.elim }
    all_goals try { exact cy.elim }
    exact h.imp (fun h => ⟨congrArg (A (k := k) (d := d)) h.1,congrArg (A (k := k) (d := d)) h.2⟩)
      (fun h => ⟨congrArg (A (k := k) (d := d)) h.1,congrArg (A (k := k) (d := d)) h.2⟩)

#print axioms no_even_cycle
end OneChordFamily

namespace OneChordFamily
open Finset

abbrev EdgeLabels (k d : ℕ) := (Fin d × Fin (k-1)) ⊕ (Unit ⊕ (Bool × Fin (d-k)))

def labelEdge {k d : ℕ} (hd : 2 ≤ d) : EdgeLabels k d → Sym2 (Vert k d)
  | .inl (a,b) => s(A a,B b)
  | .inr (.inl _) => s(A (hub hd false),A (hub hd true))
  | .inr (.inr (t,p)) => s(A (hub hd t),L t p)

theorem labels_injective {k d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (labelEdge (k := k) hd) := by
  intro a b h
  rcases a with ⟨i,j⟩ | (u | ⟨t,p⟩) <;> rcases b with ⟨i',j'⟩ | (u' | ⟨t',p'⟩)
  all_goals simp [labelEdge,Sym2.eq_iff] at h ⊢
  all_goals try tauto
  all_goals trivial

theorem label_is_edge {k d : ℕ} (hd : 2 ≤ d) (a : EdgeLabels k d) :
    labelEdge hd a ∈ (graph k d hd).edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  rcases a with ⟨i,j⟩ | (u | ⟨t,p⟩)
  · exact True.intro
  · exact Or.inl ⟨rfl,rfl⟩
  · rfl

theorem card_edges {k d : ℕ} (hd : 2 ≤ d) :
    d*(k-1)+1+2*(d-k) ≤ (graph k d hd).edgeFinset.card := by
  let inj : EdgeLabels k d ↪ (graph k d hd).edgeFinset :=
    ⟨fun a => ⟨labelEdge hd a,label_is_edge hd a⟩,
      fun _ _ h => labels_injective hd (congrArg Subtype.val h)⟩
  have h := Fintype.card_le_of_injective inj inj.injective
  simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_unit,Fintype.card_bool,Nat.add_assoc] using h

theorem degree_cap {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (x : Vert k d) :
    (graph k d (hk.trans hkd)).degree x ≤ d := by
  classical
  let nd := hk.trans hkd
  let G := graph k d nd
  have nb (y z : Vert k d) : z ∈ G.neighborFinset y ↔ Rel nd y z :=
    G.mem_neighborFinset y z
  rcases x with x | (x | ⟨p,l⟩)
  · by_cases hx : ∃ t, x = hub nd t
    · obtain ⟨t,rfl⟩ := hx
      let ex : Finset (Vert k d) :=
        {A (hub nd (!t))} ∪ (univ : Finset (Fin (d-k))).map
          ⟨L t,fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2⟩
      have sub : G.neighborFinset (A (hub nd t)) ⊆ sideB k d ∪ ex := by
        intro y hy
        have e := (nb _ _).mp hy
        rcases y with a | (b | ⟨u,v⟩)
        · have eq : a = hub nd (!t) := by
            cases t <;> simp [Rel,hubs_ne nd,Ne.symm (hubs_ne nd)] at e ⊢ <;> tauto
          exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr (congrArg A eq)))
        · exact mem_union_left _ (mem_map.mpr ⟨b,mem_univ _,rfl⟩)
        · have et : t=u := by
            change hub nd t = hub nd u at e
            cases t <;> cases u <;> simp_all [hubs_ne nd,Ne.symm (hubs_ne nd)]
          subst u
          exact mem_union_right _ (mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩))
      have up := (card_le_card sub).trans (card_union_le (sideB k d) ex)
      have exUp : ex.card ≤ 1+(d-k) := by
        exact (card_union_le _ _).trans_eq (by simp)
      have base : (sideB k d).card = k-1 := by simp [sideB]
      rw [base] at up
      change (G.neighborFinset (A (hub nd t))).card ≤ d
      omega
    · have sub : G.neighborFinset (A x) ⊆ sideB k d := by
        intro y hy
        have e := (nb _ _).mp hy
        rcases y with a | (b | ⟨u,v⟩)
        · exact (hx (e.elim (fun f => ⟨false,f.1⟩) (fun f => ⟨true,f.1⟩))).elim
        · exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
        · exact (hx ⟨u,e⟩).elim
      have hh := card_le_card sub
      have base : (sideB k d).card = k-1 := by simp [sideB]
      rw [base] at hh
      exact hh.trans (by omega)
  · let allA : Finset (Vert k d) :=
      (univ : Finset (Fin d)).map ⟨A,fun _ _ e => Sum.inl.inj e⟩
    have sub : G.neighborFinset (B x) ⊆ allA := by
      intro y hy
      have e := (nb _ _).mp hy
      rcases y with a | (b | p)
      · exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
      · exact e.elim
      · exact e.elim
    exact (card_le_card sub).trans_eq (by simp [allA])
  · have sub : G.neighborFinset (L p l) ⊆ ({A (hub nd p)} : Finset (Vert k d)) := by
      intro y hy
      have e := (nb _ _).mp hy
      rcases y with a | (b | p)
      · exact mem_singleton.mpr (congrArg A e)
      · exact e.elim
      · exact e.elim
    exact (card_le_card sub).trans (by simp; omega)

theorem degree_of_B {k d : ℕ} (hd : 2 ≤ d) (x : Fin (k-1)) :
    (graph k d hd).degree (B x) = d := by
  let f : Fin d ↪ Vert k d := ⟨A,fun _ _ e => Sum.inl.inj e⟩
  let allA := (univ : Finset (Fin d)).map f
  have eq : (graph k d hd).neighborFinset (B x) = allA := by
    ext y
    rw [(graph k d hd).mem_neighborFinset,mem_map]
    rcases y with a | (b | p)
    · exact ⟨fun _ => ⟨a,mem_univ _,rfl⟩,fun _ => trivial⟩
    · refine ⟨fun h => h.elim,?_⟩
      rintro ⟨i,_,e⟩
      cases e
    · refine ⟨fun h => h.elim,?_⟩
      rintro ⟨i,_,e⟩
      cases e
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq]
  simp [allA]

#print axioms card_edges
#print axioms degree_of_B
#print axioms degree_cap
end OneChordFamily

namespace OneChordFamily

def Close {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) : Prop :=
  a=c ∨ a=e ∨ b=c ∨ b=e ∨ Rel hd a c ∨ Rel hd a e ∨ Rel hd b c ∨ Rel hd b e

theorem close_left {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) :
    Close hd a b c e ↔ Close hd b a c e := by unfold Close; tauto
theorem close_right {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) :
    Close hd a b c e ↔ Close hd a b e c := by unfold Close; tauto

theorem close_oriented {k d : ℕ} (hd : 2 ≤ d)
    (i j : Fin d) (x y : Vert k d)
    (l : Rel hd (A i) x) (r : Rel hd (A j) y) :
    Close hd (A i) x (A j) y := by
  rcases x with a | (b | ⟨t,p⟩) <;> rcases y with a' | (b' | ⟨u,q⟩)
  · rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Close]
  · simp [Close,Rel]
  · rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases u <;> simp [Rel,Close] at r ⊢ <;> tauto
  · simp [Close,Rel]
  · simp [Close,Rel]
  · simp [Close,Rel]
  · rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases t <;> simp [Rel,Close] at l ⊢ <;> tauto
  · simp [Close,Rel]
  · change i = hub hd t at l
    change j = hub hd u at r
    subst i
    subst j
    cases t <;> cases u <;> simp [Rel,Close]

theorem endpoint_A {k d : ℕ} (hd : 2 ≤ d) {a b : Vert k d} (h : Rel hd a b) :
    (∃ i, a=A i) ∨ (∃ j, b=A j) := by
  rcases a with i | a
  · exact Or.inl ⟨i,rfl⟩
  rcases b with j | b
  · exact Or.inr ⟨j,rfl⟩
  cases a <;> cases b <;> exact h.elim

theorem all_edges_strong {k d : ℕ} (hd : 2 ≤ d) {a b c e : Vert k d}
    (l : (graph k d hd).Adj a b) (r : (graph k d hd).Adj c e) :
    Close hd a b c e := by
  rcases endpoint_A hd l with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases endpoint_A hd r with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact close_oriented hd i j b e l r
  · exact (close_right hd _ _ _ _).mpr (close_oriented hd i j b c l r.symm)
  · exact (close_left hd _ _ _ _).mpr (close_oriented hd i j a e l.symm r)
  · exact (close_left hd _ _ _ _).mpr
      ((close_right hd _ _ _ _).mpr (close_oriented hd i j a c l.symm r.symm))

#print axioms all_edges_strong
end OneChordFamily

namespace OneChordFamily

theorem boundary_arithmetic (k : ℕ) (hk : 3 ≤ k) :
    (2*k-1)*((2*k-2)-k+1) <
      (2*k-2)*(k-1)+1+2*((2*k-2)-k) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, k=t+3 := ⟨k-3,by omega⟩
  rw [show 2*(t+3)-1=2*t+5 by omega,
    show 2*(t+3)-2=2*t+4 by omega,
    show 2*t+4-(t+3)=t+1 by omega,
    show t+3-1=t+2 by omega]
  nlinarith

/-- An actual graph refuting the boundary cap in Conjecture 7 for every
forbidden even cycle of length at least six. -/
theorem boundary_counterexample (k : ℕ) (hk : 3 ≤ k) :
    ∃ (d : ℕ) (hd : 2 ≤ d), d = 2*k-2 ∧
      (∀ v, (graph k d hd).degree v ≤ d) ∧
      (∃ v, (graph k d hd).degree v = d) ∧
      (¬ ∃ x : Vert k d, ∃ p : (graph k d hd).Walk x x, p.IsCycle ∧ p.length=2*k) ∧
      (∀ a b c e : Vert k d, (graph k d hd).Adj a b → (graph k d hd).Adj c e →
        a=c ∨ a=e ∨ b=c ∨ b=e ∨ (graph k d hd).Adj a c ∨
        (graph k d hd).Adj a e ∨ (graph k d hd).Adj b c ∨ (graph k d hd).Adj b e) ∧
      (2*k-1)*(d-k+1) < (graph k d hd).edgeFinset.card := by
  let d := 2*k-2
  have hkd : k ≤ d := by dsimp [d]; omega
  have h2 : 2 ≤ k := by omega
  let hd : 2 ≤ d := h2.trans hkd
  refine ⟨d,hd,rfl,degree_cap h2 hkd,?_,no_even_cycle k d h2 hd,?_,?_⟩
  · exact ⟨B ⟨0,by omega⟩, degree_of_B hd _⟩
  · intro a b c e l r
    exact all_edges_strong hd l r
  · exact (boundary_arithmetic k hk).trans_le (card_edges hd)

#print axioms boundary_counterexample
end OneChordFamily
namespace OneChordFamily
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def witness10 : SimpleGraph (Vert 5 8) := graph 5 8 (by decide)
instance : DecidableRel witness10.Adj := fun a b =>
  inferInstanceAs (Decidable (Rel (k := 5) (d := 8) (by decide) a b))
theorem witness10_free :
    ¬ ∃ x : Vert 5 8, ∃ p : witness10.Walk x x, p.IsCycle ∧ p.length = 10 :=
  no_even_cycle 5 8 (by decide) (by decide)
theorem witness10_cap : ∀ v, witness10.degree v ≤ 8 := by decide +kernel
theorem witness10_exact_cap : witness10.degree (B (0 : Fin 4)) = 8 := by decide +kernel
theorem witness10_size : witness10.edgeFinset.card = 39 := by decide +kernel
theorem witness10_strong : ∀ a b c e : Vert 5 8, witness10.Adj a b → witness10.Adj c e →
    a=c ∨ a=e ∨ b=c ∨ b=e ∨ witness10.Adj a c ∨ witness10.Adj a e ∨
      witness10.Adj b c ∨ witness10.Adj b e := by
  intro a b c e l r
  exact all_edges_strong (k := 5) (d := 8) (by decide) l r
theorem witness10_violates : (2*5-1)*(8-5+1) < witness10.edgeFinset.card := by
  rw [witness10_size]
  decide
#print axioms witness10_free
#print axioms witness10_cap
#print axioms witness10_exact_cap
#print axioms witness10_size
#print axioms witness10_strong
#print axioms witness10_violates
end OneChordFamily
