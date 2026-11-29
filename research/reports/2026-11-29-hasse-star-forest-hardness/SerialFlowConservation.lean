import Mathlib

namespace SerialFlowConservation
open scoped BigOperators

theorem split_weight {W a b c d : ℕ} (hb : b < W) (hd : d < W)
    (eq : W*a+b = W*c+d) : a=c ∧ b=d := by
  have hm := congrArg (fun n : ℕ => n % W) eq
  have hbd : b = d := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hm
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel eq), rfl⟩

theorem tag_step {H s h q cap : ℕ}
    (big : 2 < H) (small : 2*cap < H) (qcap : q ≤ cap)
    (balance : H+2*(s+1) = h*(H+2*s)+2*q) : h=1 ∧ q=1 := by
  have h0 : h ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at balance
    omega
  have h2 : ¬ 2 ≤ h := by
    intro htwo
    have hb := Nat.mul_le_mul_right (H + 2*s) htwo
    omega
  have he : h=1 := by omega
  rw [he, one_mul] at balance
  exact ⟨he, by omega⟩

/-- Carry layer 0 is just the source item and layer m enters the sink.
Each carry label is its actual payload in [0,U]. Real-edge subsets use arbitrary
labels (two labels are not identified if their payload values coincide). -/
theorem injector_normal_form {E : Type*} [DecidableEq E]
    (m H W U : ℕ) (carry : ℕ → Finset (Fin (U+1)))
    (edges domain : ℕ → Finset E) (payload : ℕ → E → ℕ)
    (big : 2 < H) (sourceDomain : carry 0 ⊆ {Fin.last U})
    (source : W*(H+2*m)+U =
      W*((carry 0).card*(H+2*m)) + ∑ c ∈ carry 0, (c : ℕ))
    (hUW : U < W)
    (subset : ∀ a < m, edges a ⊆ domain a)
    (hcap : ∀ a < m, 2*(domain a).card < H)
    (low_in : ∀ a < m, (∑ c ∈ carry a, (c : ℕ)) < W)
    (low_out : ∀ a < m,
      (∑ c ∈ carry (a+1), (c : ℕ)) + (∑ e ∈ edges a, payload a e) < W)
    (balance : ∀ a < m,
      W*((carry a).card*(H+2*(m-a))) + (∑ c ∈ carry a, (c : ℕ)) =
      W*((carry (a+1)).card*(H+2*(m-(a+1)))+2*(edges a).card) +
      ((∑ c ∈ carry (a+1), (c : ℕ)) + ∑ e ∈ edges a, payload a e)) :
    carry 0 = {Fin.last U} ∧
    (∀ a ≤ m, (carry a).card=1) ∧
    (∀ a < m, ∃ e ∈ domain a, ∃ q r : Fin (U+1),
      edges a = {e} ∧ carry a = {q} ∧ carry (a+1) = {r} ∧
      (q : ℕ) = (r : ℕ) + payload a e) := by
  have hs : carry 0 = {Fin.last U} := by
    by_contra hn
    have he : carry 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxval : x = Fin.last U := Finset.mem_singleton.mp (sourceDomain hx)
      apply hn
      apply Finset.Subset.antisymm sourceDomain
      intro y hy
      have hyval := Finset.mem_singleton.mp hy
      rwa [hyval, ← hxval]
    rw [he, Finset.card_empty, zero_mul, mul_zero, Finset.sum_empty, zero_add] at source
    have hp : 0 < W*(H+2*m) := Nat.mul_pos (by omega) (by omega)
    omega
  have locally : ∀ a < m, (carry a).card = 1 →
      ((carry (a+1)).card=1 ∧ (edges a).card=1) ∧
      (∑ c ∈ carry a, (c : ℕ)) =
      ((∑ c ∈ carry (a+1), (c : ℕ)) + ∑ e ∈ edges a, payload a e) := by
    intro a ha hcard
    obtain ⟨htag,hpay⟩ := split_weight (low_in a ha) (low_out a ha) (balance a ha)
    rw [hcard, one_mul, show m-a=m-(a+1)+1 by omega] at htag
    exact ⟨tag_step big (hcap a ha) (Finset.card_le_card (subset a ha)) htag, hpay⟩
  have each : ∀ a ≤ m, (carry a).card=1 := by
    intro a
    induction a with
    | zero => intro _; simp [hs]
    | succ a ih =>
      intro h
      exact (locally a (by omega) (ih (by omega))).1.1
  refine ⟨hs, each, ?_⟩
  intro a ha
  obtain ⟨⟨hn,he⟩,hp⟩ := locally a ha (each a (by omega))
  obtain ⟨e,heq⟩ := Finset.card_eq_one.mp he
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (each a (by omega))
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hn
  refine ⟨e, subset a ha (by simp [heq]), q, r, heq, hq, hr, ?_⟩
  simpa [heq,hq,hr] using hp

/-- The outgoing carry is a deterministic function of the previous carry and
the chosen real-edge payload. Explicit supply is tracked via conservation. -/
theorem path_prefix (a : ℕ → ℕ) (q : ℕ → ℕ) (speed : ℕ)
    (conserves : ∀ i < speed, q i = q (i+1) + a i) :
    ∀ t ≤ speed, q t + (∑ i ∈ Finset.range t, a i) = q 0 := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [Finset.sum_range_succ]
    have h := conserves t (by omega)
    have hp := ih (by omega)
    omega

theorem residual_exists_unique (a : ℕ → ℕ) {m M U : ℕ}
    (bounded : ∀ i < m, a i ≤ M) (supply : m*M ≤ U) :
    ∃ q : ℕ → ℕ,
      q 0 = U ∧ (∀ t ≤ m, q t ≤ U) ∧
      (∀ t < m, q t = q (t+1)+a t) ∧
      (∀ r : ℕ → ℕ, r 0 = U → (∀ t < m, r t = r (t+1)+a t) →
        ∀ t ≤ m, r t=q t) := by
  let pref : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, a i
  have leU : ∀ t ≤ m, pref t ≤ U := by
    intro t ht
    calc
      pref t ≤ ∑ _i ∈ Finset.range t, M :=
        Finset.sum_le_sum (fun i hi => bounded i (by have := Finset.mem_range.mp hi; omega))
      _ = t*M := by simp
      _ ≤ m*M := Nat.mul_le_mul_right M ht
      _ ≤ U := supply
  refine ⟨fun t => U - pref t, by simp [pref], fun t _ => Nat.sub_le _ _, ?_, ?_⟩
  · intro t ht
    have hp : pref (t+1) = pref t + a t := Finset.sum_range_succ ..
    have hn := leU (t+1) (by omega)
    change U - pref t = U - pref (t+1) + a t
    omega
  · intro r hr hcon t ht
    have h := path_prefix a r m hcon t ht
    rw [hr] at h
    change r t + pref t = U at h
    change r t = U - pref t
    omega

theorem color_selector_one {V : Type*} [DecidableEq V]
    (k W p : ℕ) (sel : Finset V) (payload : V → ℕ)
    (kbig : 2 ≤ k) (hp : p < W) (hlo : (∑ v ∈ sel, payload v) < W)
    (balance : W*(k-1)+p = W*((sel.card)*(k-1)) + ∑ v ∈ sel, payload v) :
    ∃ v, sel={v} ∧ p=payload v := by
  obtain ⟨hc,hloeq⟩ := split_weight hp hlo balance
  have hs : sel.card = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k-1)
    simpa using hc.symm
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hs
  exact ⟨v,hv,by simpa [hv] using hloeq⟩

/-- The pair node recovers the unique endpoint labels of its incoming real
edge. Both roles can initially select arbitrary labelled subsets. -/
theorem pair_role_one {L R : Type*} [DecidableEq L] [DecidableEq R]
    {W C : ℕ} (left : Finset L) (right : Finset R)
    (codeL : L → ℕ) (codeR : R → ℕ) (u : L) (v : R)
    (injL : Function.Injective codeL) (injR : Function.Injective codeR)
    (posL : 0 < codeL u) (posR : 0 < codeR v)
    (digitL : codeL u < C) (digitSum : (∑ x ∈ left, codeL x) < C)
    (hin : codeL u + C*codeR v < W)
    (hout : (∑ x ∈ left, codeL x) + C*(∑ y ∈ right, codeR y) < W)
    (balance : W*2+(codeL u+C*codeR v) =
      W*(left.card+right.card)+((∑ x ∈ left, codeL x) + C*(∑ y ∈ right, codeR y))) :
    left={u} ∧ right={v} := by
  obtain ⟨ht, hp⟩ := split_weight hin hout balance
  obtain ⟨hr, hl⟩ := split_weight digitL digitSum
    (by simpa only [Nat.add_comm] using hp)
  have hleft : left.card ≠ 0 := by
    intro hz
    rw [Finset.card_eq_zero.mp hz, Finset.sum_empty] at hl
    omega
  have hright : right.card ≠ 0 := by
    intro hz
    rw [Finset.card_eq_zero.mp hz, Finset.sum_empty] at hr
    omega
  have hcl : left.card = 1 := by omega
  have hcr : right.card = 1 := by omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hcl
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hcr
  rw [hx, hy]
  exact ⟨congrArg _ (injL (by simpa [hx] using hl.symm)),
    congrArg _ (injR (by simpa [hy] using hr.symm))⟩

theorem endpoint_code_injective (B : ℕ) : Function.Injective (fun x : ℕ => B*x+x^2) := by
  apply StrictMono.injective
  intro x y hh
  have hp : x^2 < y^2 := Nat.pow_lt_pow_left hh (by decide)
  have hm := Nat.mul_le_mul_left B hh.le
  change B*x+x^2 < B*y+y^2
  omega

theorem sum_bound_by_card {X : Type*} (S : Finset X) (f : X → ℕ) (A : ℕ)
    (bound : ∀ x ∈ S, f x ≤ A) : (∑ x ∈ S, f x) ≤ S.card*A := by
  calc
    _ ≤ ∑ _x ∈ S, A := Finset.sum_le_sum bound
    _ = _ := by simp

/-- The digit bound at the pair is derived only after the W-tag has
bounded the total selection by two. No global bound on all pair candidates
in base C is needed. -/
theorem pair_role_one_of_pointwise {L R : Type*} [DecidableEq L] [DecidableEq R]
    {W C A : ℕ} (left : Finset L) (right : Finset R)
    (codeL : L → ℕ) (codeR : R → ℕ) (u : L) (v : R)
    (injL : Function.Injective codeL) (injR : Function.Injective codeR)
    (posL : 0 < codeL u) (posR : 0 < codeR v)
    (hu : codeL u ≤ A) (pointwise : ∀ x ∈ left, codeL x ≤ A) (base : 2*A < C)
    (hin : codeL u + C*codeR v < W)
    (hout : (∑ x ∈ left, codeL x) + C*(∑ y ∈ right, codeR y) < W)
    (balance : W*2+(codeL u+C*codeR v) =
      W*(left.card+right.card)+((∑ x ∈ left, codeL x) + C*(∑ y ∈ right, codeR y))) :
    left={u} ∧ right={v} := by
  have hc := (split_weight hin hout balance).1
  have hleft : left.card ≤ 2 := by omega
  have hm := Nat.mul_le_mul_right A hleft
  apply pair_role_one left right codeL codeR u v injL injR posL posR (by omega) ?_ hin hout balance
  exact lt_of_le_of_lt ((sum_bound_by_card left codeL A pointwise).trans hm) base

/-- Separate per-role payload equalities at a color. The role sets index
incidences, not IDs: repeated IDs do not get collapsed by the sum. -/
theorem color_roles_extract {L R : Type*} {C A k dL dR val : ℕ}
    (left : Finset L) (right : Finset R) (codeL : L → ℕ) (codeR : R → ℕ)
    (hl : left.card=dL) (hk : dL ≤ k)
    (valbound : val ≤ A) (pointwise : ∀ x ∈ left, codeL x ≤ A) (base : k*A < C)
    (balance : (∑ x ∈ left, codeL x) + C*(∑ y ∈ right, codeR y) =
      (dL+C*dR)*val) :
    (∑ x ∈ left, codeL x) = dL*val ∧ (∑ y ∈ right, codeR y) = dR*val := by
  have hbL := sum_bound_by_card left codeL A pointwise
  rw [hl] at hbL
  have hdL := Nat.mul_le_mul_right A hk
  have hL := lt_of_le_of_lt (hbL.trans hdL) base
  have hval := lt_of_le_of_lt ((Nat.mul_le_mul_left dL valbound).trans hdL) base
  have hbal : C*(∑ y ∈ right, codeR y)+(∑ x ∈ left, codeL x) =
       C*(dR*val)+dL*val := by
    rw [Nat.add_comm (C * _) _, balance]
    ring
  obtain ⟨hR, hL⟩ := split_weight hL hval hbal
  exact ⟨hL, hR⟩

#print axioms color_roles_extract
#print axioms pair_role_one_of_pointwise
#print axioms pair_role_one
#print axioms endpoint_code_injective
#print axioms injector_normal_form
#print axioms path_prefix
#print axioms residual_exists_unique
#print axioms color_selector_one

end SerialFlowConservation
