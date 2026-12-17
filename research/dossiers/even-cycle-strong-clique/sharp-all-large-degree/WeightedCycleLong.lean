import WeightedCycleSupport

namespace StrongCliqueWeighted

variable {V : Type*}

def cycleWeight (w : V → V → ℕ) : List V → ℕ
  | [] => 0
  | a :: t => pathWeight w ((a :: t) ++ [a])

def HasCycleWeight (w : V → V → ℕ) (s : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ cycleWeight w l = s

theorem cycleWeight_cons (w : V → V → ℕ) (a : V) (t : List V) :
    cycleWeight w (a :: t) =
      pathWeight w (a :: t) + w ((a :: t).getLast (by simp)) a :=
  weight_snoc w a (a :: t) (by simp)

theorem cycleWeight_snoc_cons (w : V → V → ℕ) (a : V) (t : List V) (x : V) :
    cycleWeight w (a :: (t ++ [x])) =
      pathWeight w (a :: t) + w ((a :: t).getLast (by simp)) x + w x a := by
  rw [cycleWeight_cons]
  change pathWeight w ((a :: t) ++ [x]) +
        w (((a :: t) ++ [x]).getLast (by simp)) a = _
  rw [List.getLast_concat, weight_snoc w x (a :: t) (by simp)]

theorem cycleWeight_of_head (w : V → V → ℕ) (l : List V) (a : V)
    (ha : l.head? = some a) : cycleWeight w l = pathWeight w (l ++ [a]) := by
  cases l with
  | nil => simp at ha
  | cons b t =>
    have h : b = a := by simpa using ha
    subst b
    rfl

theorem weight_insert (w : V → V → ℕ) (u x v : V) (t : List V) :
    ∀ p : List V, pathWeight w (p ++ u :: x :: v :: t) + w u v =
      pathWeight w (p ++ u :: v :: t) + w u x + w x v
  | [] => by simp only [List.nil_append, pathWeight_cons₂]; omega
  | b :: p => by
    have h := weight_insert w u x v t p
    cases p <;> simp only [List.cons_append, List.nil_append, pathWeight_cons₂] at * <;> omega

theorem nodup_insert {p t : List V} {x : V} (h : (p ++ t).Nodup)
    (hx : x ∉ p ++ t) : (p ++ x :: t).Nodup := by
  have hd := List.nodup_append.mp h
  have hm : x ∉ t := fun hm ↦ hx (List.mem_append.mpr (Or.inr hm))
  refine List.nodup_append.mpr ⟨hd.1, List.nodup_cons.mpr ⟨hm, hd.2.1⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · intro hax
    exact hx (List.mem_append.mpr (Or.inl (hax ▸ ha)))
  · exact hd.2.2 a ha b hb

theorem list_snoc_decomp : ∀ (l : List V), l ≠ [] → ∃ p z, l = p ++ [z]
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: t, _ => by
      obtain ⟨p, z, h⟩ := list_snoc_decomp (b :: t) (by simp)
      exact ⟨a :: p, z, congrArg (a :: ·) h⟩

/-- A doubled path on k vertices and one spare vertex force a simple
weight-2k cycle: close directly or insert the spare vertex. -/
theorem cycle_of_long_red (w : V → V → ℕ) (hsym : ∀ x y, w x y = w y x)
    (hw : ∀ x y, w x y = 1 ∨ w x y = 2) (k : ℕ) (hk : 3 ≤ k)
    (a x : V) (t : List V) (hL : (a :: t).length = k)
    (hn : (a :: t).Nodup) (hr : Red w (a :: t)) (hx : x ∉ a :: t) :
    HasCycleWeight w (2*k) := by
  have hp := red_weight w (a :: t) hr
  have hlast : (a :: t).getLast (by simp) ∈ a :: t := List.getLast_mem (by simp)
  rcases hw ((a :: t).getLast (by simp)) a with hclose | hclose
  · have hc : cycleWeight w (a :: t) = 2*k-1 := by
      rw [cycleWeight_cons, hclose]
      omega
    rcases adjacent_change_or_constant (w x) a t with h | h
    · obtain ⟨pre, u, v, post, heq, hdiff⟩ := h
      have hR : w u v = 2 := by
        have ha : Red w (pre ++ u :: v :: post) := heq ▸ hr
        exact (List.isChain_cons_cons.mp (List.isChain_append.mp ha).2.1).1
      let l := pre ++ u :: x :: v :: post
      have hn' : l.Nodup := by
        have h₁ : ((pre ++ [u]) ++ v :: post).Nodup := by
          simpa [List.append_assoc] using
            (show (pre ++ u :: v :: post).Nodup from heq ▸ hn)
        have h₂ : x ∉ (pre ++ [u]) ++ v :: post := by
          simpa [List.append_assoc] using
            (show x ∉ pre ++ u :: v :: post from heq ▸ hx)
        simpa [l, List.append_assoc] using nodup_insert h₁ h₂
      have hl : 3 ≤ l.length := by
        have hh := congrArg List.length heq
        simp [l, List.length_append] at hh ⊢
        omega
      have hhd : l.head? = some a := by
        cases pre with
        | nil => simpa [l] using congrArg List.head? heq.symm
        | cons b p => simpa [l] using congrArg List.head? heq.symm
      have hh := weight_insert w u x v (post ++ [a]) pre
      have hh' : cycleWeight w l + w u v =
          cycleWeight w (a :: t) + w u x + w x v := by
        rw [cycleWeight_of_head w l a hhd, cycleWeight_of_head w (a :: t) a (by simp)]
        rw [heq]
        simpa [l, List.append_assoc] using hh
      have hu := hw x u
      have hv := hw x v
      have hs := hsym u x
      refine ⟨l, hn', hl, ?_⟩
      omega
    · rcases hw x a with hblue | hred
      · have hb : w ((a :: t).getLast (by simp)) x = 1 :=
          (hsym _ x).trans ((h _ hlast).trans hblue)
        refine ⟨a :: (t ++ [x]), nodup_snoc hn hx, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append] at *
          omega
        · rw [cycleWeight_snoc_cons, hb, hblue]
          omega
      · have ht : t ≠ [] := by
          intro h0
          simp [h0] at hL
          omega
        obtain ⟨r, b, ht'⟩ := list_snoc_decomp t ht
        have hsub : ∀ y ∈ a :: r, y ∈ a :: t := by
          intro y hy
          rw [ht']
          exact List.mem_append.mpr (Or.inl hy)
        have hredP : Red w (a :: r) := by
          rw [ht'] at hr
          exact red_prefix_snoc hr
        have hnP : (a :: r).Nodup := by
          rw [ht'] at hn
          exact (List.nodup_append.mp hn).1
        have hlenP : (a :: r).length + 1 = k := by
          rw [ht'] at hL
          simpa [List.length_append] using hL
        have hwP := red_weight w (a :: r) hredP
        have hb : w ((a :: r).getLast (by simp)) x = 2 :=
          (hsym _ x).trans ((h _ (hsub _ (List.getLast_mem (by simp)))).trans hred)
        refine ⟨a :: (r ++ [x]), nodup_snoc hnP (fun hmem ↦ hx (hsub _ hmem)), ?_, ?_⟩
        · simp only [List.length_cons, List.length_append] at *
          omega
        · rw [cycleWeight_snoc_cons, hb, hred]
          omega
  · refine ⟨a :: t, hn, hL ▸ hk, ?_⟩
    rw [cycleWeight_cons, hclose]
    omega

#print axioms cycle_of_long_red

end StrongCliqueWeighted
