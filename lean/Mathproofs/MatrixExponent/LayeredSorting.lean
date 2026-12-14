import Mathproofs.MatrixExponent.Sorting

namespace Mathproofs.MatrixExponent.Batcher

def pairLayers (h : ℕ) (xs ys : List (List Comparator)) : List (List Comparator) :=
  List.zipWith (fun x y => x ++ y.map (Comparator.shift h)) xs ys

def mergeLayers : ℕ → Bool → List (List Comparator)
  | 0, _ => []
  | w+1, asc =>
    let h := 2^w
    let q := mergeLayers w asc
    layerPrefix h h asc :: pairLayers h q q

def sortLayers : ℕ → Bool → List (List Comparator)
  | 0, _ => []
  | w+1, asc =>
    pairLayers (2^w) (sortLayers w true) (sortLayers w false) ++ mergeLayers (w+1) asc

theorem mergeLayers_depth (w : ℕ) (asc : Bool) :
    (mergeLayers w asc).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [mergeLayers, pairLayers, ih]

theorem sortLayers_depth (w : ℕ) (asc : Bool) :
    2 * (sortLayers w asc).length = w * (w+1) := by
  induction w generalizing asc with
  | zero => rfl
  | succ w ih =>
    have h := ih true
    have h' := ih false
    have he : (sortLayers w true).length = (sortLayers w false).length := by omega
    simp only [sortLayers, pairLayers, List.length_append, List.length_zipWith,
      mergeLayers_depth, ← he, min_self]
    have H : (w + 1) * (w + 1 + 1) = w * (w + 1) + 2 * (w + 1) := by ring
    omega

def Separate (c d : Comparator) : Prop :=
  c.left ≠ d.left ∧ c.left ≠ d.right ∧ c.right ≠ d.left ∧ c.right ≠ d.right

def ValidLayer (n : ℕ) (l : List Comparator) : Prop :=
  (∀ c ∈ l, Bounded n c) ∧ l.Pairwise Separate

private theorem mem_pairLayers {h : ℕ} {xs ys : List (List Comparator)} {l : List Comparator}
    (hl : l ∈ pairLayers h xs ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, l = x ++ y.map (Comparator.shift h) := by
  induction xs generalizing ys with
  | nil => simp [pairLayers] at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp [pairLayers] at hl
    | cons y ys =>
      simp only [pairLayers, List.zipWith_cons_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · exact ⟨x, by simp, y, by simp, hl⟩
      · obtain ⟨x', hx', y', hy', he⟩ := ih hl
        exact ⟨x', by simp [hx'], y', by simp [hy'], he⟩

private theorem validLayer_append_shift {h : ℕ} {x y : List Comparator}
    (hx : ValidLayer h x) (hy : ValidLayer h y) :
    ValidLayer (h+h) (x ++ y.map (Comparator.shift h)) := by
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · have hc' := hx.1 c hc
      exact ⟨hc'.1, by have := hc'.2; omega⟩
    · obtain ⟨d, hd, he⟩ := List.mem_map.mp hc
      subst c
      have h' := hy.1 d hd
      rcases h' with ⟨hl, hr⟩
      simp only [Bounded, Comparator.shift]
      exact ⟨by omega, by omega⟩
  · rw [List.pairwise_append, List.pairwise_map]
    refine ⟨hx.2, hy.2.imp ?_, ?_⟩
    · intro c d hcd
      rcases hcd with ⟨h1,h2,h3,h4⟩
      simp only [Separate, Comparator.shift]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro c hc d hd
      obtain ⟨q, _, he⟩ := List.mem_map.mp hd
      subst d
      have ⟨hl, hr⟩ := hx.1 c hc
      simp only [Separate, Comparator.shift]
      exact ⟨by omega, by omega, by omega, by omega⟩

private theorem validLayer_prefix (h : ℕ) (asc : Bool) :
    ValidLayer (h+h) (layerPrefix h h asc) := by
  constructor
  · intro c hc
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hc
    subst c
    have hi' := List.mem_range.mp hi
    change i < i + h ∧ i + h < h + h
    exact ⟨by omega, by omega⟩
  · unfold layerPrefix
    rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hit := List.getElem_range hi
    have hjt := List.getElem_range hj
    rw [hit, hjt]
    simp only [List.length_range] at hi hj
    change i ≠ j ∧ i ≠ j+h ∧ i+h ≠ j ∧ i+h ≠ j+h
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem mergeLayers_valid (w : ℕ) (asc : Bool) :
    ∀ l ∈ mergeLayers w asc, ValidLayer (2^w) l := by
  induction w with
  | zero => simp [mergeLayers]
  | succ w ih =>
    intro l hl
    simp only [mergeLayers, List.mem_cons] at hl
    have H : (2:ℕ)^(w+1)=2^w+2^w := by rw [pow_succ]; omega
    rw [H]
    rcases hl with h|h
    · rw [h]; exact validLayer_prefix (2^w) asc
    · obtain ⟨x,hx,y,hy,he⟩ := mem_pairLayers h
      rw [he]
      exact validLayer_append_shift (ih x hx) (ih y hy)

theorem sortLayers_valid (w : ℕ) (asc : Bool) :
    ∀ l ∈ sortLayers w asc, ValidLayer (2^w) l := by
  induction w generalizing asc with
  | zero => simp [sortLayers]
  | succ w ih =>
    intro l hl
    simp only [sortLayers, List.mem_append] at hl
    rcases hl with hl|hl
    · obtain ⟨x,hx,y,hy,he⟩ := mem_pairLayers hl
      have H : (2:ℕ)^(w+1)=2^w+2^w := by rw [pow_succ]; omega
      rw [H, he]
      exact validLayer_append_shift (ih true x hx) (ih false y hy)
    · exact mergeLayers_valid (w+1) asc l hl


private theorem execute_prefix_congr_layer {α : Type*} [LinearOrder α]
    (cs : List Comparator) (n : ℕ) (hb : ∀ c ∈ cs, Bounded n c)
    (x y : ℕ → α) (he : ∀ i < n, x i = y i) (i : ℕ) (hi : i < n) :
    execute cs x i = execute cs y i := by
  induction cs generalizing x y with
  | nil => exact he i hi
  | cons c cs ih =>
    have h := hb c (by simp)
    change c.left < c.right ∧ c.right < n at h
    change execute cs (c.run x) i = execute cs (c.run y) i
    apply ih (fun d hd => hb d (List.mem_cons_of_mem c hd))
    intro j hj
    simp only [Comparator.run, he c.left (by omega), he c.right h.2, he j hj]

private theorem execute_parallel_commutes_layer {α : Type*} [LinearOrder α]
    (p q : List Comparator) (h : ℕ) (hb : ∀ c ∈ p, Bounded h c) (x : ℕ → α) :
    execute (q.map (Comparator.shift h)) (execute p x) =
      execute p (execute (q.map (Comparator.shift h)) x) := by
  funext i
  by_cases hi : i < h
  · rw [execute_shift_keeps_below q _ hi]
    apply execute_prefix_congr_layer p h hb _ _ _ _ hi
    intro j hj
    exact (execute_shift_keeps_below q x hj).symm
  · have hh : h ≤ i := by omega
    rw [execute_keeps_above _ hh hb]
    obtain ⟨j, rfl⟩ : ∃ j, i = j+h := ⟨i-h, by omega⟩
    rw [execute_shift_at, execute_shift_at]
    congr 1
    funext j
    exact execute_keeps_above x (by omega) hb

private theorem execute_pairLayers {α : Type*} [LinearOrder α]
    (xs ys : List (List Comparator)) (h : ℕ) (hlen : xs.length = ys.length)
    (hb : ∀ c ∈ xs.flatten, Bounded h c) (x : ℕ → α) :
    execute (pairLayers h xs ys).flatten x =
      execute (ys.flatten.map (Comparator.shift h)) (execute xs.flatten x) := by
  induction xs generalizing ys x with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hb' : ∀ c ∈ as.flatten, Bounded h c := by
        intro c hc
        exact hb c (by simp [hc])
      simp only [pairLayers, List.zipWith_cons_cons, List.flatten_cons, List.map_append,
        execute_append]
      change execute (pairLayers h as bs).flatten _ = _
      rw [ih bs hlen' hb']
      rw [execute_parallel_commutes_layer as.flatten b h hb']

private theorem layered_bounded_flatten {n : ℕ} {xs : List (List Comparator)}
    (h : ∀ l ∈ xs, ValidLayer n l) : ∀ c ∈ xs.flatten, Bounded n c := by
  intro c hc
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hc
  exact (h l hl).1 c hm

theorem execute_mergeLayers {α : Type*} [LinearOrder α] (w : ℕ) (asc : Bool) (x : ℕ → α) :
    execute (mergeLayers w asc).flatten x = execute (merge w asc) x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    simp only [mergeLayers, List.flatten_cons, execute_append]
    rw [execute_pairLayers _ _ _ rfl (layered_bounded_flatten (mergeLayers_valid w asc))]
    rw [ih]
    have hs (u : ℕ → α) :
        execute ((mergeLayers w asc).flatten.map (Comparator.shift (2^w))) u =
          execute ((merge w asc).map (Comparator.shift (2^w))) u := by
      funext i
      by_cases hi : i < 2^w
      · rw [execute_shift_keeps_below _ _ hi, execute_shift_keeps_below _ _ hi]
      · obtain ⟨j,rfl⟩ : ∃ j, i=j+2^w := ⟨i-2^w, by omega⟩
        rw [execute_shift_at, execute_shift_at, ih]
    rw [hs]
    simp [merge, layerPrefix, execute_append]

theorem execute_sortLayers {α : Type*} [LinearOrder α] (w : ℕ) (asc : Bool) (x : ℕ → α) :
    execute (sortLayers w asc).flatten x = execute (sort w asc) x := by
  induction w generalizing asc x with
  | zero => rfl
  | succ w ih =>
    have hlen : (sortLayers w true).length = (sortLayers w false).length := by
      have h := sortLayers_depth w true
      have h' := sortLayers_depth w false
      omega
    simp only [sortLayers, List.flatten_append, execute_append, execute_mergeLayers]
    rw [execute_pairLayers _ _ _ hlen (layered_bounded_flatten (sortLayers_valid w true))]
    rw [ih true]
    have hs (u : ℕ → α) :
        execute ((sortLayers w false).flatten.map (Comparator.shift (2^w))) u =
          execute ((sort w false).map (Comparator.shift (2^w))) u := by
      funext i
      by_cases hi : i < 2^w
      · rw [execute_shift_keeps_below _ _ hi, execute_shift_keeps_below _ _ hi]
      · obtain ⟨j,rfl⟩ : ∃ j, i=j+2^w := ⟨i-2^w, by omega⟩
        rw [execute_shift_at, execute_shift_at, ih false]
    rw [hs]
    simp [sort, execute_append]

theorem execute_sortLayers_sorted {α : Type*} [LinearOrder α] (w : ℕ) (x : ℕ → α)
    (i j : ℕ) (hij : i ≤ j) (hj : j < 2^w) :
    execute (sortLayers w true).flatten x i ≤ execute (sortLayers w true).flatten x j := by
  rw [execute_sortLayers]
  exact execute_sort_sorted w x i j hij hj

#print axioms execute_sortLayers_sorted
#print axioms execute_sortLayers

#print axioms sortLayers_depth
#print axioms sortLayers_valid
end Mathproofs.MatrixExponent.Batcher
