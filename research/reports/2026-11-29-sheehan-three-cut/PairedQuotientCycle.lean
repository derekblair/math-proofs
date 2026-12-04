import Std

namespace PairedQuotient

def Walk {V : Type} (A : V → V → Prop) (u : V) : List V → V → Prop
  | [], v => A u v
  | x :: xs, v => A u x ∧ Walk A x xs v

theorem join {V : Type} {A : V → V → Prop} (p q : List V) (u v w : V)
    (hp : Walk A u p v) (hq : Walk A v q w) :
    Walk A u (p ++ v :: q) w := by
  induction p generalizing u with
  | nil => exact ⟨hp, hq⟩
  | cons x xs ih => exact ⟨hp.1, ih x hp.2⟩

theorem reverse {V : Type} {A : V → V → Prop}
    (sym : ∀ ⦃x y⦄, A x y → A y x) (p : List V) (u v : V)
    (hp : Walk A u p v) : Walk A v p.reverse u := by
  induction p generalizing u with
  | nil => exact sym hp
  | cons x xs ih =>
    simpa only [List.reverse_cons] using
      (join xs.reverse [] v x u (ih x hp.2) (sym hp.1))

/-- Cut Q into two literal paths and traverse the second backwards.
    The two new centers cross-connect the fragments, using all old
    path vertices. The no-repetition premise names the unswapped roster. -/
theorem bridge_splice {V : Type} {A : V → V → Prop}
    (sym : ∀ ⦃x y⦄, A x y → A y x) (p q : List V)
    (x₁ w u x₂ c₁ c₂ : V)
    (hp : Walk A x₁ p w) (hq : Walk A u q x₂)
    (hw : A w c₂) (hx : A c₂ x₂)
    (hu : A u c₁) (hc : A c₁ x₁)
    (hd : (x₁ :: (p ++ [w,c₂,x₂] ++ q ++ [u,c₁])).Nodup) :
    Walk A x₁ (p ++ [w,c₂,x₂] ++ q.reverse ++ [u,c₁]) x₁ ∧
      (x₁ :: (p ++ [w,c₂,x₂] ++ q.reverse ++ [u,c₁])).Nodup := by
  have rs := reverse sym q u x₂ hq
  have huc : Walk A u [c₁] x₁ := ⟨hu,hc⟩
  have hxw : Walk A x₂ (q.reverse ++ [u,c₁]) x₁ :=
    join q.reverse [c₁] x₂ u x₁ rs huc
  have tail : Walk A w (c₂ :: x₂ :: (q.reverse ++ [u,c₁])) x₁ := ⟨hw,hx,hxw⟩
  refine ⟨?_, ?_⟩
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (join p (c₂ :: x₂ :: (q.reverse ++ [u,c₁])) x₁ w x₁ hp tail)
  · exact ((List.Perm.append_right [u,c₁]
      ((List.reverse_perm q).append_left (p ++ [w,c₂,x₂]))).cons x₁).nodup_iff.mpr hd

theorem forest_singleton_lower_bound (m p s : Nat) (hm : 0 < m)
    (h : 2*p+s=3*m) (hf : p≤m-1) : m+2≤s := by omega

theorem simple_singleton_forces_density (m p s : Nat)
    (h : 2*p+s=3*m) (hs : s≤m) : m≤p := by omega

#print axioms bridge_splice
#print axioms forest_singleton_lower_bound
#print axioms simple_singleton_forces_density

end PairedQuotient