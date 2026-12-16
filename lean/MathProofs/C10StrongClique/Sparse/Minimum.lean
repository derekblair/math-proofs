import MathProofs.C10StrongClique.Ports.Main
import MathProofs.C10StrongClique.Contacts.Search
import MathProofs.C10StrongClique.Six.SevenSet

/-! Among six-edge matchings choose one whose endpoints span the fewest
ambient edges. Moving one endpoint to a new vertex must preserve or
increase its degree into the other eleven. -/

namespace C10Profile.Sparse
open Finset Ports Contacts

abbrev Index := P 1
def mate (x : Index) : Index := ⟨x.val ^^^ 1,by fin_cases x <;> decide⟩

variable {V : Type} {G H : SimpleGraph V} {c : Index ↪ V}

def paired (H : SimpleGraph V) (c : Index ↪ V) :=
  ∀ i : Fin 6, H.Adj (c (side i false)) (c (side i true))

def Least (G H : SimpleGraph V) [DecidableRel G.Adj] (c : Index ↪ V) :=
  ∀ b : Index ↪ V, paired H b → Six.edges G (univ.map c) ≤ Six.edges G (univ.map b)

variable [DecidableRel G.Adj]

theorem Least.relabel (h : Least G H c) {b : Index ↪ V} (inc : ∀ i, ∃ j, b i = c j) :
    Least G H b := by
  have sub : univ.map b ⊆ univ.map c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,t⟩ := inc i
    exact mem_map.mpr ⟨j,mem_univ _,t.symm⟩
  intro a ha
  rw [eq_of_subset_of_card_le sub (by simp)]
  exact h a ha

variable [Fintype V]

theorem choose [DecidableRel H.Adj] {d : ℕ} (e : Excess G H d) (small : SmallMatching H 6)
    {a : Exchange.I 6 ↪ V} (edges : ∀ i, H.Adj (a (i,false)) (a (i,true))) :
    ∃ g ∈ Scaffold.bank6, ∃ b : Index ↪ V, Least G H b ∧
      Model G H b (graph g) (fun _ _ => true) := by
  classical
  obtain ⟨_,_,_,c₀,M⟩ := realize_model (n := 1) e.cap small
    (Scaffold.six e.sub e.strong e.free) (a := a) edges
  let A := univ.filter (paired H)
  obtain ⟨c,hc,min⟩ := exists_min_image A (fun f => Six.edges G (univ.map f))
    ⟨c₀,mem_filter.mpr ⟨mem_univ _,M.pair⟩⟩
  have h : Least G H c := fun b hb => min b (mem_filter.mpr ⟨mem_univ _,hb⟩)
  let s (i : ℕ) := c ⟨i % 12,Nat.mod_lt _ (by decide)⟩
  have p : Scaffold.Paired H s 6 := by
    constructor
    · intro i j hi hj eq
      have t : i % 12 = j % 12 := congrArg Fin.val (c.injective eq)
      omega
    · intro i hi
      let j : Fin 6 := ⟨i,hi⟩
      have a : s (2*i) = c (side j false) :=
        congrArg c (Fin.ext (Nat.mod_eq_of_lt (show 2*i < 12 by omega)))
      have b : s (2*i+1) = c (side j true) :=
        congrArg c (Fin.ext (Nat.mod_eq_of_lt (show 2*i+1 < 12 by omega)))
      rw [a,b]
      exact (mem_filter.mp hc).2 j
  obtain ⟨g,hg,⟨r⟩⟩ := Scaffold.six e.sub e.strong e.free p
  have size := r.size
  let b : Index ↪ V := ⟨fun i => r.lab i,fun i j eq =>
    Fin.ext (r.injective _ _ (by omega) (by omega) eq)⟩
  have pair : paired H b := fun i => r.before_adj p.2 i.isLt
  let f : Exchange.I 6 ↪ V := ⟨fun x => b (side x.1 x.2),by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have t := congrArg Fin.val (b.injective eq)
    change 2*i.val + u.toNat = 2*j.val + v.toNat at t
    cases u <;> cases v <;> simp at t ⊢ <;> omega⟩
  have base := Exchange.basic (H := H) (c := f) ⟨pair,small⟩
  refine ⟨g,hg,b,h.relabel ?_,fun i j q => r.edge _ _ (by omega) (by omega) q,
    fun _ _ _ => rfl,pair,?_⟩
  · intro i
    obtain ⟨j,_,eq⟩ := r.in_range (k := i.val) (by omega)
    exact ⟨⟨j%12,Nat.mod_lt _ (by decide)⟩,eq⟩
  intro x y xy
  by_contra! no
  exact base.1 x y xy (fun _ => no.1 _) (fun _ => no.2 _)

variable [DecidableEq V]

theorem exchange (h : Least G H c) (pair : paired H c) {x : Index} {z : V}
    (oz : Off c z) (a : H.Adj (c x) z) :
    let S := univ.map c \ {c (mate x)}
    Six.num G S (c (mate x)) ≤ Six.num G S z := by
  let y := mate x
  let b : Index ↪ V := ⟨fun i => if i = y then z else c i,by
    intro i j eq
    dsimp at eq
    split at eq <;> split at eq
    · exact ‹i = y›.trans ‹j = y›.symm
    · exact (oz _ eq).elim
    · exact (oz _ eq.symm).elim
    · exact c.injective eq⟩
  have ok : paired H b := by
    intro i
    change H.Adj (if side i false = y then z else c (side i false))
      (if side i true = y then z else c (side i true))
    have l : side (n := 1) i false = y → x = side i true :=
      (show ∀ (i : Fin 6) (j : Index), side i false = mate j → j = side i true by decide) i x
    have r : side (n := 1) i true = y → x = side i false :=
      (show ∀ (i : Fin 6) (j : Index), side i true = mate j → j = side i false by decide) i x
    have ne : side (n := 1) i false ≠ side i true :=
      (show ∀ i, side (n := 1) i false ≠ side i true by decide) i
    split <;> split
    · exact (ne (‹side i false = y›.trans ‹side i true = y›.symm)).elim
    · exact (l ‹_›) ▸ a.symm
    · exact (r ‹_›) ▸ a
    · exact pair i
  let S := univ.map c \ {c y}
  have eq : univ.map b = insert z S := by
    ext w
    simp only [mem_map,mem_univ,true_and,mem_insert, S,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      change (if i = y then z else c i) = z ∨ _
      by_cases t : i = y
      · exact .inl (ite_eq_left t)
      exact .inr ⟨⟨i,(ite_eq_right t).symm⟩,fun e => t (c.injective ((ite_eq_right t).symm.trans e))⟩
    · rintro (rfl|⟨⟨i,rfl⟩,ne⟩)
      · exact ⟨y,ite_eq_left rfl⟩
      · exact ⟨i,ite_eq_right (fun e => ne (congrArg c e))⟩
  have rest : univ.map c = insert (c y) S := by
    have hy : c y ∈ univ.map c := mem_map.mpr ⟨y,mem_univ _,rfl⟩
    simp [S,sdiff_singleton_eq_erase,insert_erase hy]
  have out : z ∉ S := by
    intro hz
    obtain ⟨i,_,e⟩ := mem_map.mp (mem_sdiff.mp hz).1
    exact oz i e.symm
  have le := h b ok
  rw [eq,rest,Six.add _ S _ (by simp [S]),Six.add _ S _ out] at le
  exact Nat.le_of_add_le_add_left le

end C10Profile.Sparse
