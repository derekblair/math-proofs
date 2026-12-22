import C8ShardedAtlas

namespace C8Skeleton

theorem bank4_symm (i : Fin bank4.length) :
    ∀ a b, a < bank4[i.val]!.length → b < bank4[i.val]!.length →
      adj bank4[i.val]! a b = adj bank4[i.val]! b a := by
  have check : ∀ q : Fin 15, ∀ a b : Fin 8,
      adj bank4[q.val]! a.val b.val = adj bank4[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 15, bank4[q.val]!.length = 8 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support4_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ (i : Fin bank4.length) (R : Realized G spoke 4 bank4[i.val]!),
      ∃ r, r.length = 8 ∧
        (∀ a b, a < 8 → b < 8 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 4 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank4_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

#print axioms support4_atlas_of_certificates

end C8Skeleton

namespace C8Skeleton

theorem normalized_support4_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 8 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support4_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 8 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 8) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank4[i.val]!).length = 8 := R.size
  let c : Fin 8 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 8 := ⟨2*k.val, by omega⟩
    let b : Fin 8 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 4 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 8) : ∃ j : Fin 8, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

#print axioms normalized_support4_of_certificates
end C8Skeleton

