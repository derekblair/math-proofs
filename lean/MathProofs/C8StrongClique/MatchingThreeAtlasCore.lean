import MathProofs.C8StrongClique.C8ShardedAtlas

namespace C8Skeleton

theorem bank3_symm (i : Fin bank3.length) :
    ∀ a b, a < bank3[i.val]!.length → b < bank3[i.val]!.length →
      adj bank3[i.val]! a b = adj bank3[i.val]! b a := by
  have check : ∀ q : Fin 4, ∀ a b : Fin 6,
      adj bank3[q.val]! a.val b.val = adj bank3[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 4, bank3[q.val]!.length = 6 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support3_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ (i : Fin bank3.length) (R : Realized G spoke 3 bank3[i.val]!),
      ∃ r, r.length = 6 ∧
        (∀ a b, a < 6 → b < 6 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank3.length, Nonempty (Realized G spoke 3 bank3[i.val]!) := by
    have injTo (k : Nat) (hk : k ≤ 3) : InjectiveOnPrefix spoke (2*k) :=
      fun i j hi hj h => inj i j (by omega) (by omega) h
    have hTo (k : Nat) (hk : k ≤ 3) :
        ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
      fun j hj => spokeH j (by omega)
    let r1 := startOne spoke (injTo 1 (by omega)) (sub (spokeH 0 (by omega)))
    obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by omega)) (hTo 2 (by omega)) sub strong free
      (stage_2 ⟨0,by decide⟩)
    exact nextStage r2 inj spokeH sub strong free (stage_3 i2)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank3_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn


end C8Skeleton

namespace C8Skeleton

theorem normalized_support3_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 6 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support3_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 6 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 6) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank3[i.val]!).length = 6 := R.size
  let c : Fin 6 ↪ V := ⟨fun a => R.lab (q a).val, by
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
    let a : Fin 6 := ⟨2*k.val, by omega⟩
    let b : Fin 6 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 3 := by have := (q a).isLt; dsimp [t]; omega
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
  · have inside (a : Fin 6) : ∃ j : Fin 6, c a = spoke j.val := by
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

end C8Skeleton
