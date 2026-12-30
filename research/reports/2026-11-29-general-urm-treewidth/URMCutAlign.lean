import URMCutRep

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {t n m : ℕ}
    {M : Finset (Sym2 V)} {td : NiceTD V} {f : V → Fin (t+1)}
    {x : Row (t+1) n m} {ρ : V → ℚ} {φ : ℚ ↪o ℚ}

def unitScale : ℚ ↪o ℚ := OrderEmbedding.ofStrictMono id (fun _ _ h => h)

/-- The branch code prescribes the *new* common rational coordinates
of every old live pin. Off-bag padding need not obey the code. -/
theorem Realized.on_code (a : Realized M td f x) (fit : Program.InjectiveOnBag td.bag f)
    {I : Type} [Fintype I] (mask : Fin (t+1) → Bool) (eq : mask = x.1)
    (j : Fin m → I) (c : Code (Pins mask I)) (ok : Respects mask (Summary.Bits.decode x) j c) :
    ∃ ρ φ, Rep M td f x ρ φ ∧
      ∀ i : Pins mask (Fin m), scale φ (x.2.2.2.2 (token mask i)).val =
        ((c (expose mask j i)).val : ℚ) := by
  subst mask
  let u := fun i : Pins x.1 (Fin m) => ((x.2.2.2.2 (token x.1 i)).val : ℚ)
  let v := fun i : Pins x.1 (Fin m) => ((c (expose x.1 j i)).val : ℚ)
  have cmp (i k) : u i ≤ u k ↔ v i ≤ v k := by
    simp only [u,v,Nat.cast_le]
    change x.2.2.2.2 (token x.1 i) ≤ x.2.2.2.2 (token x.1 k) ↔
      c (expose x.1 j i) ≤ c (expose x.1 j k)
    rw [← pin_le,← ok i k,decide_eq_true_eq]
  obtain ⟨ψ,pin⟩ := Piece.align u v cmp
  obtain ⟨σ,rep⟩ := a.on_scale fit ψ
  exact ⟨σ,ψ,rep,pin⟩

theorem code_values {I : Type} [Fintype I] (x : Row (t+1) n m)
    (mask : Fin (t+1) → Bool) (eq : mask = x.1) (j : Fin m → I)
    (c : Code (Pins mask I)) (φ θ : ℚ ↪o ℚ)
    (pin : ∀ i : Pins mask (Fin m), scale φ (x.2.2.2.2 (token mask i)).val =
      scale θ (c (expose mask j i)).val) :
    (univ.image (fun i : Pins mask (Fin m) => (c (expose mask j i)).val)).image (scale θ) =
      readRanks x φ := by
  subst mask
  rw [image_image,readRanks_eq]
  exact image_congr (fun i _ => (pin i).symm)

theorem from_shows {z : Output.Entry (t+1)} {K : Finset ℚ}
    (safe : Safe (original M ρ td))
    (paired : ∀ a b, s(a,b) ∈ td.introEdges → s(a,b) ∈ M → ρ a = ρ b)
    (origin : K ⊆ (Graph.ground M td).image ρ)
    (shown : Shows z.2.2.1 (slots M td f) (fun v => ρ v.val) K
      (cuts (original M ρ td) (fun v : ↥(Graph.boundary M td) => v.val))) :
    ∃ ψ, Rep M td f (canonical z.2.2.1) ρ ψ ∧ readRanks (canonical z.2.2.1) ψ = K := by
  obtain ⟨ψ,ranks,values,view⟩ := shown
  exact ⟨ψ,⟨safe,paired,fun v hv => ranks ⟨v,hv⟩,view,values.symm ▸ origin⟩,values⟩

theorem Rep.forget {u : V} {g : V → Fin (t+1)} (rep : Rep M td g x ρ φ)
    (ready : Ready M td g x) (fit : Program.InjectiveOnBag td.bag g)
    (hu : u ∈ td.bag) (stay : ∀ v ∈ td.bag.erase u, g v = f v)
    {z} (hz : Forget.branch x (g u) = some z) :
    ∃ ψ, Rep M (.forgetV u td) f (canonical z.2.2.1) ρ ψ ∧
      readRanks (canonical z.2.2.1) ψ = (Forget.remaining x (g u)).image (scale φ) := by
  let parent := NiceTD.forgetV u td
  let s := slots M parent f
  have old (v : ↥(Graph.boundary M parent)) : v.val ∈ Graph.boundary M td := by
    obtain ⟨mem,sat⟩ := mem_inter.mp v.property
    exact mem_inter.mpr ⟨(mem_erase.mp mem).2,sat⟩
  have slot (v : ↥(Graph.boundary M parent)) : s v = g v.val :=
    (stay _ (mem_inter.mp v.property).1).symm
  have ne (v : ↥(Graph.boundary M parent)) : s v ≠ g u := by
    rw [slot]
    exact fun e => (mem_erase.mp (mem_inter.mp v.property).1).1
      (fit v.val (mem_inter.mp (old v)).1 u hu e)
  have hit (v) : Forget.clear (g u) x.1 (s v) = true := by
    rw [Forget.clear,if_neg (ne v),slot]
    exact ready.hit ⟨v.val,old v⟩
  have sub := (Forget.projection x (g u) hz).subset
  unfold Forget.branch at hz
  split at hz
  · have shown := scan_shows φ s _ _ _ _ _ _ hit hz
    have rank : (fun v => scale φ (RowJoin.onBag 0 (vertexRank x) (common s n 1 v))) =
        fun v => ρ v.val := by
      funext v
      simp [common,RowJoin.onBag,slot]
      exact rep.ranks _ (old v)
    have shift : cuts (rowNet x φ) (side s n) =
        cuts (all (Forget.pairs x (g u)) (Numbering.scaled φ ∘ segment x)) (common s n 1) := by
      refine rename_cuts _ _ _ _ (Forget.move (g u)) id
        (Function.LeftInverse.injective (Forget.undo_move (g u))) ?_
        (fun _ _ => trivial) (fun i _ => ⟨i,trivial,rfl⟩) (fun _ => .inl rfl) (fun _ => rfl)
      intro v
      exact if_neg (ne v)
    have view : cuts (rowNet x φ) (side s n) =
        cuts (original M ρ parent) (fun v : ↥(Graph.boundary M parent) => v.val) := by
      apply (cuts_eq ..).mpr
      intro w v y
      change reaches (rowNet x φ) w (.inl (s v)) (.inl (s y)) ↔ _
      rw [slot,slot]
      exact rep.paths w (old v) (old y)
    rw [rank,← shift,view] at shown
    exact from_shows (td := parent) (f := f) (z := z) rep.safe rep.paired
      (Subset.trans (image_subset_image sub) rep.origin) shown
  · contradiction

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.Realized.on_code
#print axioms URMForestLift.Reduction.Cut.code_values
#print axioms URMForestLift.Reduction.Cut.from_shows
#print axioms URMForestLift.Reduction.Cut.Rep.forget
