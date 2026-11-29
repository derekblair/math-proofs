import AmbientCore

namespace StrongCliqueWeighted

variable {W : Type*}

/-- Alternating between equal-size sides, from a distinguished left
vertex to its hub. The support has a transparent containment bound. -/
theorem zigzag_to_hub (G : SimpleGraph W) (hub : W) :
    ∀ (xs ys : List W) (z : W), xs.length = ys.length →
      xs.Nodup → ys.Nodup →
      (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) →
      hub ∉ xs → hub ∉ ys → z ∉ xs → z ∉ ys →
      G.Adj z hub →
      (∀ a ∈ xs, G.Adj a hub) →
      (∀ b ∈ ys, G.Adj z b) →
      (∀ a ∈ xs, ∀ b ∈ ys, G.Adj a b) →
      ∃ p : G.Walk z hub, p.length = 2*xs.length+1 ∧ p.support.Nodup ∧
        ∀ a ∈ p.support, a = z ∨ a = hub ∨ a ∈ xs ∨ a ∈ ys
  | [], [], z, _, _, _, _, _, _, _, _, hz, _, _, _ => by
    refine ⟨.cons hz .nil, by simp, ?_, ?_⟩
    · simp [hz.ne]
    · simp
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | a :: xs, b :: ys, z, hl, hnx, hny, hDis, huX, huY, hzX, hzY, hz, hX, hY, hXY => by
    have hnX := List.nodup_cons.mp hnx
    have hnY := List.nodup_cons.mp hny
    have haY : a ∉ ys := fun h ↦ hDis a (by simp) a (by simp [h]) rfl
    have hab : a ≠ b := hDis a (by simp) b (by simp)
    have hbX : b ∉ xs := fun h ↦ hDis b (by simp [h]) b (by simp) rfl
    have hsub : ∀ (x : W), x ∈ xs → x ∈ a :: xs := fun x h ↦ List.mem_cons_of_mem _ h
    have hsub' : ∀ (x : W), x ∈ ys → x ∈ b :: ys := fun x h ↦ List.mem_cons_of_mem _ h
    have hTail := zigzag_to_hub G hub xs ys a (by simpa using hl) hnX.2 hnY.2
      (fun x hx y hy ↦ hDis x (hsub x hx) y (hsub' y hy))
      (fun h ↦ huX (hsub hub h)) (fun h ↦ huY (hsub' hub h)) hnX.1 haY
      (hX a (by simp)) (fun x hx ↦ hX x (hsub x hx))
      (fun y hy ↦ hXY a (by simp) y (hsub' y hy))
      (fun x hx y hy ↦ hXY x (hsub x hx) y (hsub' y hy))
    obtain ⟨p, hpL, hpN, hpS⟩ := hTail
    have hbp : b ∉ p.support := by
      intro h
      rcases hpS b h with h | h | h | h
      · exact hab h.symm
      · exact huY (by simp [h])
      · exact hbX h
      · exact hnY.1 h
    have hzp : z ∉ p.support := by
      intro h
      rcases hpS z h with h | h | h | h
      · exact hzX (by simp [h])
      · exact hz.ne h
      · exact hzX (hsub z h)
      · exact hzY (hsub' z h)
    have hzb : z ≠ b := (hY b (by simp)).ne
    let q : G.Walk z hub := .cons (hY b (by simp)) (.cons (hXY a (by simp) b (by simp)).symm p)
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [q, SimpleGraph.Walk.length_cons, hpL, List.length_cons]
      omega
    · simp [q, List.nodup_cons, hzb, hzp, hbp, hpN]
    · intro x hx
      simp only [q, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (by simp [h])))
      · rcases hpS x h with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl (by simp [h])))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hsub x h)))
        · exact Or.inr (Or.inr (Or.inr (hsub' x h)))

/-- Two disjoint equal-size stars whose leaves are completely joined
contain a cycle through both hubs and every leaf. -/
theorem cycle_of_two_star_cross (G : SimpleGraph W) (u v : W)
    (xs ys : List W) (hlen : xs.length = ys.length) (hsize : 2 ≤ xs.length)
    (huv : u ≠ v) (hnx : xs.Nodup) (hny : ys.Nodup)
    (hDis : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b)
    (huX : u ∉ xs) (huY : u ∉ ys) (hvX : v ∉ xs) (hvY : v ∉ ys)
    (hX : ∀ a ∈ xs, G.Adj u a) (hY : ∀ b ∈ ys, G.Adj v b)
    (hXY : ∀ a ∈ xs, ∀ b ∈ ys, G.Adj a b) :
    ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 2*xs.length+2 := by
  obtain _ | ⟨a, xs⟩ := xs
  · simp at hsize
  obtain _ | ⟨c, xs⟩ := xs
  · simp at hsize
  obtain _ | ⟨b, ys⟩ := ys
  · simp at hlen
  obtain _ | ⟨d, ys⟩ := ys
  · simp at hlen
  have hx : ∀ x ∈ xs, x ∈ a :: c :: xs := by
    intro x h
    simp [h]
  have hy : ∀ x ∈ ys, x ∈ b :: d :: ys := by
    intro x h
    simp [h]
  have htX := List.nodup_cons.mp (List.nodup_cons.mp hnx).2
  have htY := List.nodup_cons.mp (List.nodup_cons.mp hny).2
  have hcY : c ∉ ys := fun h ↦ hDis c (by simp) c (hy c h) rfl
  obtain ⟨p,hpL,hpN,hpS⟩ := zigzag_to_hub G u xs ys c (by simpa using hlen)
    htX.2 htY.2 (fun x hm y hm' ↦ hDis x (hx x hm) y (hy y hm'))
    (fun h ↦ huX (hx u h)) (fun h ↦ huY (hy u h)) htX.1 hcY
    (hX c (by simp)).symm (fun x h ↦ (hX x (hx x h)).symm)
    (fun y h ↦ hXY c (by simp) y (hy y h))
    (fun x h y h' ↦ hXY x (hx x h) y (hy y h'))
  have hOut : ∀ z, z ≠ c → z ≠ u → z ∉ xs → z ∉ ys → z ∉ p.support := by
    intro z h₁ h₂ h₃ h₄ h
    rcases hpS z h with h | h | h | h
    · exact h₁ h
    · exact h₂ h
    · exact h₃ h
    · exact h₄ h
  have ha_not := List.nodup_cons.mp hnx |>.1
  have hb_not := List.nodup_cons.mp hny |>.1
  have hAc : a ≠ c := fun h ↦ ha_not (by simp [h])
  have hBd : b ≠ d := fun h ↦ hb_not (by simp [h])
  have haU : a ≠ u := (hX a (by simp)).ne.symm
  have hbU : b ≠ u := fun h ↦ huY (by simp [← h])
  have hdU : d ≠ u := fun h ↦ huY (by simp [← h])
  have haV : a ≠ v := fun h ↦ hvX (by simp [← h])
  have hbV : b ≠ v := (hY b (by simp)).ne.symm
  have hdV : d ≠ v := (hY d (by simp)).ne.symm
  have haB : a ≠ b := hDis a (by simp) b (by simp)
  have haD : a ≠ d := hDis a (by simp) d (by simp)
  have haP : a ∉ p.support := hOut a hAc haU
    (fun h ↦ ha_not (List.mem_cons_of_mem _ h))
    (fun h ↦ hDis a (by simp) a (hy a h) rfl)
  have hbP : b ∉ p.support := hOut b (hDis c (by simp) b (by simp)).symm hbU
    (fun h ↦ hDis b (hx b h) b (by simp) rfl)
    (fun h ↦ hb_not (List.mem_cons_of_mem _ h))
  have hvP : v ∉ p.support := hOut v (fun h ↦ hvX (by simp [h])) huv.symm
    (fun h ↦ hvX (hx v h)) (fun h ↦ hvY (hy v h))
  have hdP : d ∉ p.support := hOut d (hDis c (by simp) d (by simp)).symm hdU
    (fun h ↦ hDis d (hx d h) d (by simp) rfl) htY.1
  let r : G.Walk a u := .cons (hXY a (by simp) b (by simp))
    (.cons (hY b (by simp)).symm (.cons (hY d (by simp))
      (.cons (hXY c (by simp) d (by simp)).symm p)))
  have hrN : r.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [r, List.nodup_cons, haB, haV, haD, haP, hbV, hBd, hbP,
      hdV.symm, hvP, hdP, hpN]
  let q : G.Walk u u := .cons (hX a (by simp)) r
  have hqL : q.length = 2*(a :: c :: xs).length+2 := by
    simp only [q,r,SimpleGraph.Walk.length_cons,hpL,List.length_cons]
    omega
  refine ⟨q, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hqL⟩
  simp [q, SimpleGraph.Walk.tail_cons, hrN]

#print axioms zigzag_to_hub
#print axioms cycle_of_two_star_cross

end StrongCliqueWeighted
