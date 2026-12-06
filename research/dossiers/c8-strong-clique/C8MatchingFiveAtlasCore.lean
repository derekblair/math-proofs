import C8ShardedAtlas

namespace C8Skeleton

theorem bank5_symm (i : Fin bank5.length) :
    ∀ a b, a < bank5[i.val]!.length → b < bank5[i.val]!.length →
      adj bank5[i.val]! a b = adj bank5[i.val]! b a := by
  have check : ∀ q : Fin 19, ∀ a b : Fin 10,
      adj bank5[q.val]! a.val b.val = adj bank5[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 19, bank5[q.val]!.length = 10 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support5_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank5.length, Certifies chartBank bank5[i.val]! (missingEdges bank5[i.val]!))
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ (i : Fin bank5.length) (R : Realized G spoke 5 bank5[i.val]!),
      ∃ r, r.length = 10 ∧
        (∀ a b, a < 10 → b < 10 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank5.length, Nonempty (Realized G spoke 5 bank5[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 5 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank5_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

#print axioms support5_atlas_of_certificates

end C8Skeleton

namespace C8Skeleton

theorem normalized_support5_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank5.length, Certifies chartBank bank5[i.val]! (missingEdges bank5[i.val]!))
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 10 ↪ V,
      (∀ a b : Fin 10, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 5, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 10 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support5_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 10 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 10) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank5[i.val]!).length = 10 := R.size
  let c : Fin 10 ↪ V := ⟨fun a => R.lab (q a).val, by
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
    let a : Fin 10 := ⟨2*k.val, by omega⟩
    let b : Fin 10 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 5 := by have := (q a).isLt; dsimp [t]; omega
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
  · have inside (a : Fin 10) : ∃ j : Fin 10, c a = spoke j.val := by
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

#print axioms normalized_support5_of_certificates
end C8Skeleton

namespace C8Skeleton
theorem choose_five_bank_certificate (chartBank : List Graph)
    (h0 : Certifies chartBank bank5[0]! (missingEdges bank5[0]!))
    (h1 : Certifies chartBank bank5[1]! (missingEdges bank5[1]!))
    (h2 : Certifies chartBank bank5[2]! (missingEdges bank5[2]!))
    (h3 : Certifies chartBank bank5[3]! (missingEdges bank5[3]!))
    (h4 : Certifies chartBank bank5[4]! (missingEdges bank5[4]!))
    (h5 : Certifies chartBank bank5[5]! (missingEdges bank5[5]!))
    (h6 : Certifies chartBank bank5[6]! (missingEdges bank5[6]!))
    (h7 : Certifies chartBank bank5[7]! (missingEdges bank5[7]!))
    (h8 : Certifies chartBank bank5[8]! (missingEdges bank5[8]!))
    (h9 : Certifies chartBank bank5[9]! (missingEdges bank5[9]!))
    (h10 : Certifies chartBank bank5[10]! (missingEdges bank5[10]!))
    (h11 : Certifies chartBank bank5[11]! (missingEdges bank5[11]!))
    (h12 : Certifies chartBank bank5[12]! (missingEdges bank5[12]!))
    (h13 : Certifies chartBank bank5[13]! (missingEdges bank5[13]!))
    (h14 : Certifies chartBank bank5[14]! (missingEdges bank5[14]!))
    (h15 : Certifies chartBank bank5[15]! (missingEdges bank5[15]!))
    (h16 : Certifies chartBank bank5[16]! (missingEdges bank5[16]!))
    (h17 : Certifies chartBank bank5[17]! (missingEdges bank5[17]!))
    (h18 : Certifies chartBank bank5[18]! (missingEdges bank5[18]!))
    (i : Fin bank5.length) :
    Certifies chartBank bank5[i.val]! (missingEdges bank5[i.val]!) := by
  have li : i.val < 19 := i.isLt
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using h0
  · simpa only [h] using h1
  · simpa only [h] using h2
  · simpa only [h] using h3
  · simpa only [h] using h4
  · simpa only [h] using h5
  · simpa only [h] using h6
  · simpa only [h] using h7
  · simpa only [h] using h8
  · simpa only [h] using h9
  · simpa only [h] using h10
  · simpa only [h] using h11
  · simpa only [h] using h12
  · simpa only [h] using h13
  · simpa only [h] using h14
  · simpa only [h] using h15
  · simpa only [h] using h16
  · simpa only [h] using h17
  · simpa only [h] using h18

#print axioms choose_five_bank_certificate
end C8Skeleton
