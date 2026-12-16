import MathProofs.C10StrongClique.Pentagon
import MathProofs.C10StrongClique.Density

/-! On six vertices, a graph of maximum degree two with at most five
edges has a pentagon in its complement. -/

namespace C10Profile.Middle
open Finset SimpleGraph

variable {V : Type} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]

theorem drop (n : Fintype.card V = 6) {x : V}
    (small : K.edgeFinset.card ≤ K.degree x + 2) :
    ∃ p : Fin 5 ↪ V, (∀ i, p i ≠ x) ∧ ∀ i, ¬ K.Adj (p i) (p (i+1)) := by
  classical
  let J := K.induce {x}ᶜ
  have eq : J.edgeFinset.card = K.edgeFinset.card - K.degree x :=
    (card_edgeFinset_induce_compl_singleton K x).trans (card_edgeFinset_deleteIncidenceSet K x)
  obtain ⟨p,hp⟩ := Common.pentagon J (by omega) (by
    rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V))]; omega)
  exact ⟨p.trans (Function.Embedding.subtype _),fun i => (p i).property,hp⟩

omit [Fintype V] [DecidableRel K.Adj] in
private theorem cycle {a b c d e : V} (dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
    b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e)
    (ab : ¬ K.Adj a b) (bc : ¬ K.Adj b c) (cd : ¬ K.Adj c d)
    (de : ¬ K.Adj d e) (ea : ¬ K.Adj e a) :
    ∃ p : Fin 5 ↪ V, ∀ i, ¬ K.Adj (p i) (p (i+1)) := by
  let p : Fin 5 → V := ![a,b,c,d,e]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dist
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm,h7.symm,h8.symm,h9.symm,h10.symm]
  refine ⟨⟨p,inj⟩,?_⟩
  intro i
  fin_cases i
  · exact ab
  · exact bc
  · exact cd
  · exact de
  · exact ea

private theorem third (cap : ∀ v, K.degree v ≤ 2) {v r s t : V}
    (vr : K.Adj v r) (vs : K.Adj v s) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) :
    ¬ K.Adj v t := by
  classical
  intro vt
  have inc : ({r,s,t} : Finset V) ⊆ K.neighborFinset v := by
    simp [insert_subset_iff,vr,vs,vt]
  have h := card_le_card inc
  simp [rs,rt,st] at h
  have := cap v
  omega

private theorem two {v r s : V} (vr : K.Adj v r) (vs : K.Adj v s) (rs : r ≠ s) :
    2 ≤ K.degree v := by
  classical
  have inc : ({r,s} : Finset V) ⊆ K.neighborFinset v := by simp [insert_subset_iff,vr,vs]
  simpa [rs] using card_le_card inc

set_option maxHeartbeats 1000000 in
theorem sparse (n : Fintype.card V = 6) (cap : ∀ v, K.degree v ≤ 2)
    (few : K.edgeFinset.card ≤ 5) :
    ∃ p : Fin 5 ↪ V, ∀ i, ¬ K.Adj (p i) (p (i+1)) := by
  classical
  by_cases easy : ∃ x, K.edgeFinset.card ≤ K.degree x + 2
  · obtain ⟨x,h⟩ := easy
    obtain ⟨p,_,hp⟩ := drop K n h
    exact ⟨p,hp⟩
  push Not at easy
  obtain ⟨x,hx⟩ : ∃ x, K.degree x = 2 := by
    by_contra! bad
    have bound (v : V) : K.degree v ≤ 1 := by have := cap v; have := bad v; omega
    have t := sum_le_sum (s := univ) (fun v _ => bound v)
    rw [sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ,n] at t
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (f := fun v => K.degree v) (s := univ) (by
      rw [sum_degrees_eq_twice_card_edges]
      obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have := easy w
      omega)
    have := easy v
    omega
  obtain ⟨u,hu⟩ := Common.pick (show 2 ≤ (K.neighborFinset x).card by simpa using hx.ge)
  let y := u 0
  let z := u 1
  have xy : K.Adj x y := (K.mem_neighborFinset _ _).mp (hu 0)
  have xz : K.Adj x z := (K.mem_neighborFinset _ _).mp (hu 1)
  have yz : y ≠ z := fun e => (by decide : (0 : Fin 2) ≠ 1) (u.injective e)
  let S := (insert x (K.neighborFinset x))ᶜ
  have sz : S.card = 3 := by simp [S,card_compl,n,hx]
  obtain ⟨p,hp⟩ := Common.pick sz.ge
  have win (i) : x ≠ p i ∧ ¬ K.Adj x (p i) := by
    have h := mem_compl.mp (hp i)
    exact ⟨fun e => h (by rw [← e]; simp),
      fun e => h (mem_insert_of_mem ((K.mem_neighborFinset _ _).mpr e))⟩
  have yp (i) : y ≠ p i := fun e => (win i).2 (e ▸ xy)
  have zp (i) : z ≠ p i := fun e => (win i).2 (e ▸ xz)
  have diff (i j) (h : i ≠ j) : p i ≠ p j := fun e => h (p.injective e)
  have finish (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (a : ¬ K.Adj (p i) (p j)) (b : ¬ K.Adj y (p j)) (c : ¬ K.Adj y (p k)) :
      ∃ p : Fin 5 ↪ V, ∀ i, ¬ K.Adj (p i) (p (i+1)) :=
    cycle K ⟨(win i).1,(win j).1,xy.ne,(win k).1,diff _ _ ij,(yp i).symm,
      diff _ _ ik,(yp j).symm,diff _ _ jk,yp k⟩
      (win i).2 a (fun e => b e.symm) c (fun e => (win k).2 e.symm)
  by_cases touch : ∃ i, K.Adj y (p i)
  · obtain ⟨i,hi⟩ := touch
    obtain ⟨j,k,ij,ik,jk⟩ := (show ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
    have a := third K cap xy.symm hi (win i).1 (win j).1 (diff _ _ ij)
    have b := third K cap xy.symm hi (win i).1 (win k).1 (diff _ _ ik)
    by_cases edge : K.Adj (p i) (p j)
    · exact finish i k j ik ij jk.symm
        (third K cap hi.symm edge (yp j) (yp k) (diff _ _ jk)) b a
    · exact finish i j k ij ik jk edge a b
  push Not at touch
  by_cases tri : ∀ i j, i ≠ j → K.Adj (p i) (p j)
  case neg =>
    push Not at tri
    obtain ⟨i,j,ij,gap⟩ := tri
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
    exact finish i j k ij ik jk gap (touch j) (touch k)
  have own (i) : 2 ≤ K.degree (p i) := by
    obtain ⟨j,k,ij,ik,jk⟩ := (show ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
    exact two K (tri i j ij) (tri i k ik) (diff _ _ jk)
  have gap : ¬ K.Adj y z := by
    intro link
    have sy := two K xy.symm link xz.ne
    have sz' := two K xz.symm link.symm xy.ne
    have lo (v) : 2 ≤ K.degree v := by
      by_cases h : v ∈ S
      · have eq : univ.map p = S := eq_of_subset_of_card_le
          (fun _ hv => by obtain ⟨i,_,rfl⟩ := mem_map.mp hv; exact hp i)
          (by simp [sz])
        rw [← eq] at h
        obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact own i
      have h' : v = x ∨ K.Adj x v := by rw [or_iff_not_imp_left]; simpa [S] using h
      rcases h' with rfl|e
      · exact hx.ge
      by_cases a : y = v
      · exact a ▸ sy
      by_cases b : z = v
      · exact b ▸ sz'
      exact (third K cap xy xz yz a b e).elim
    have t := sum_le_sum (s := univ) (fun v _ => lo v)
    rw [sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ,n] at t
    omega
  have b := third K cap (tri 1 0 (by decide)) (tri 1 2 (by decide))
    (diff _ _ (by decide)) (zp 0).symm (zp 2).symm
  exact cycle K ⟨(win 0).1,xy.ne,xz.ne,(win 1).1,(yp 0).symm,(zp 0).symm,
    diff 0 1 (by decide),yz,yp 1,zp 1⟩
    (win 0).2 (fun e => touch 0 e.symm) gap (fun e => b e.symm) (fun e => (win 1).2 e.symm)

end C10Profile.Middle
