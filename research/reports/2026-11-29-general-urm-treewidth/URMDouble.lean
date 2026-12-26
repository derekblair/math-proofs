import URMParent

namespace URMForestLift.Reduction.Piece

variable {E F V W R : Type} [LinearOrder W]

theorem safeEmbedding (d : Data E V W R) (e : Data F V W R)
    {a : Set E} {c : Set F} {s : E → Prop} {t : F → Prop}
    (left : On d.ends d.weight a s) (right : On e.ends e.weight c t)
    (f : a → c) (inj : Function.Injective f)
    (ends : ∀ i, d.ends i.val = e.ends (f i).val)
    (score : ∀ i, d.weight i.val = e.weight (f i).val)
    (sel : d.selected = e.selected) (ok : Safe e c t) : Safe d a s := by
  intro i hi h
  by_contra lost
  obtain ⟨j,hj,eq⟩ := lostClass ((on_iff left.sub).mp left) ((on_iff right.sub).mp right)
    (f := f) (g := id) (fun x => .inl (by simp [ends x])) inj strictMono_id
    (fun x => (score x).symm) ⟨i,hi⟩ lost
  change e.weight j.val = d.weight i at eq
  exact hj (ok j.val j.property (by rw [eq,← sel]; exact h))

variable [LinearOrder E] [LinearOrder F] [LinearOrder V]
    {g r : Tree E V} {h z : Tree F V} {b : Finset V} {w : E → W} {v : F → W}
    {l : List (V × Option E)} {n : List (V × Option F)}

/-- The two presentations of the intermediate union distinguish the
same parallel edges. The second run may use independent tie decisions. -/
theorem doubleSafe (tr : Trace w b g l r) (ts : Trace v b h n z)
    {a : Set E} {c : Set F}
    (out : Exterior g b (fun j : c => h.ends j.val))
    (other : Exterior h b (fun i : ↥r.edges => r.ends i.val))
    (left : On g.ends w a (fun e => e ∈ g.edges))
    (right : On h.ends v c (fun e => e ∈ h.edges))
    (sel : W → Prop) (rank : V → R)
    (ok : ∀ i ∈ a, sel (w i) → i ∈ g.edges)
    (good : ∀ i ∈ c, sel (v i) → i ∈ h.edges)
    {u k : E ⊕ c → Prop} {t s : F ⊕ ↥r.edges → Prop}
    (full : On (Sum.elim g.ends (fun j : c => h.ends j.val))
      (Sum.elim w (fun j => v j.val)) (inputs a) u)
    (first : On (Sum.elim r.ends (fun j : c => h.ends j.val))
      (Sum.elim w (fun j => v j.val)) (active r) k)
    (second : On (Sum.elim h.ends (fun i : ↥r.edges => r.ends i.val))
      (Sum.elim v (fun i => w i.val)) (inputs c) t)
    (small : On (Sum.elim z.ends (fun i : ↥r.edges => r.ends i.val))
      (Sum.elim v (fun i => w i.val)) (active z) s) :
    Safe (glued g (fun j : c => h.ends j.val) w (fun j => v j.val) sel rank) (inputs a) u ↔
    Safe (glued z (fun i : ↥r.edges => r.ends i.val) v (fun i => w i.val) sel rank) (active z) s := by
  rw [compressedSafe tr out left sel rank ok full first,
    ← compressedSafe ts other right sel rank good second small]
  let D := glued r (fun j : c => h.ends j.val) w (fun j => v j.val) sel rank
  let H := glued h (fun i : ↥r.edges => r.ends i.val) v (fun i => w i.val) sel rank
  let swap : Subtype (active r : E ⊕ c → Prop) ≃ Subtype (inputs c : F ⊕ ↥r.edges → Prop) :=
    { toFun := fun x => match x with
        | ⟨.inl i,hi⟩ => ⟨.inr ⟨i,hi⟩,trivial⟩
        | ⟨.inr j,_⟩ => ⟨.inl j.val,j.property⟩
      invFun := fun x => match x with
        | ⟨.inl j,hj⟩ => ⟨.inr ⟨j,hj⟩,trivial⟩
        | ⟨.inr i,_⟩ => ⟨.inl i.val,i.property⟩
      left_inv := by rintro ⟨i|j,hj⟩ <;> rfl
      right_inv := by rintro ⟨i|j,hj⟩ <;> rfl }
  constructor
  · exact safeEmbedding H D second first swap.symm swap.symm.injective
      (by rintro ⟨i|j,hj⟩ <;> rfl) (by rintro ⟨i|j,hj⟩ <;> rfl) rfl
  · exact safeEmbedding D H first second swap swap.injective
      (by rintro ⟨i|j,hj⟩ <;> rfl) (by rintro ⟨i|j,hj⟩ <;> rfl) rfl

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.safeEmbedding
#print axioms URMForestLift.Reduction.Piece.doubleSafe
