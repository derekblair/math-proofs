import MathProofs.C8StrongClique.C8ShardedAtlas

namespace C8Skeleton

/-- A single transport argument suffices for all intermediate matchings.
The seed is a subgraph. Completion certifies the entire induced adjacency.
Inverting the pair-preserving permutation retains actual selected edges. -/
theorem normalize_support {V : Type*} (G H : SimpleGraph V) (spoke : ℕ → V)
    (m : ℕ) (bank chartBank : List Graph)
    (certBank : ∀ i : Fin bank.length, Certifies chartBank bank[i.val]! (missingEdges bank[i.val]!))
    (symmetry : ∀ i : Fin bank.length, ∀ a b, a < bank[i.val]!.length → b < bank[i.val]!.length →
      adj bank[i.val]! a b = adj bank[i.val]! b a)
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (seed : ∃ i : Fin bank.length, Nonempty (Realized G spoke m bank[i.val]!)) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin (2*m) ↪ V,
      (∀ a b : Fin (2*m), adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin m, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) := by
  classical
  obtain ⟨i,⟨R⟩⟩ := seed
  obtain ⟨C, hc⟩ := certBank i
  have completed : ∃ r, r.length = 2*m ∧
      (∀ a b, a < 2*m → b < 2*m → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
      ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
    refine C.covers_ambient ?_ ?_ free ?_ hc
    · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
          (by simpa only [R.size] using hb) e⟩
    · simpa only [R.size] using R.injective
    · intro a b ha hb hn
      exact missingEdges_listed (symmetry i) a b
        (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn
  obtain ⟨r,hr,he,j,p,hj,hp⟩ := completed
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin (2*m) ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin (2*m)) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank[i.val]!).length = 2*m := R.size
  let c : Fin (2*m) ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin (2*m) := ⟨2*k.val, by omega⟩
    let b : Fin (2*m) := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < m := by have := (q a).isLt; dsimp [t]; omega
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

theorem normalized_support3_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) := by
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
  exact normalize_support G H spoke 3 bank3 chartBank certBank bank3_symm spokeH free ex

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

theorem normalized_support4_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) := by
  have ex : ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 4 (by decide) (by decide) inj spokeH sub strong free)
  exact normalize_support G H spoke 4 bank4 chartBank certBank bank4_symm spokeH free ex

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

theorem normalized_support5_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank5.length, Certifies chartBank bank5[i.val]! (missingEdges bank5[i.val]!))
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 10 ↪ V,
      (∀ a b : Fin 10, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 5, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) := by
  have ex : ∃ i : Fin bank5.length, Nonempty (Realized G spoke 5 bank5[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 5 (by decide) (by decide) inj spokeH sub strong free)
  exact normalize_support G H spoke 5 bank5 chartBank certBank bank5_symm spokeH free ex

end C8Skeleton
