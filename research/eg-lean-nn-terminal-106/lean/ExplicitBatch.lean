import ReplayCertificate

namespace TriangleLift.Reflection.Batch

structure Case where
  n : ℕ
  adj : Fin n → List (Fin n)
  marked : List (Fin n)
  ports : Fin n → List (Fin n × Fin 3)
  exponent : ℕ
  witness : List (Fin n × Fin 3)

def mark (c : Case) (v : Fin c.n) : Bool := c.marked.contains v
def port (c : Case) (v w : Fin c.n) : Fin 3 := ((c.ports v).lookup w).getD 0

def adjacency (c : Case) (v w : Fin c.n) : Prop :=
  v ≠ w ∧ w ∈ c.adj v ∧ v ∈ c.adj w

instance (c : Case) : DecidableRel (adjacency c) := fun v w =>
  inferInstanceAs (Decidable (v ≠ w ∧ w ∈ c.adj v ∧ v ∈ c.adj w))

def graph (c : Case) : SimpleGraph (Fin c.n) where
  Adj := adjacency c
  symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

instance (c : Case) : DecidableRel (graph c).Adj := fun v w =>
  inferInstanceAs (Decidable (adjacency c v w))

instance (c : Case) : DecidableRel (truncatedGraph (graph c) (mark c) (port c)).Adj :=
  fun x y => inferInstanceAs (Decidable
    ((x.1 = y.1 ∧ mark c x.1 = true ∧ x.2 ≠ y.2) ∨
      (adjacency c x.1 y.1 ∧ x.2 = port c x.1 y.1 ∧ y.2 = port c y.1 x.1)))

def incidentOK (c : Case) (v : Fin c.n) : Bool :=
  (c.adj v).all (fun w => decide (v ≠ w ∧ v ∈ c.adj w)) &&
  (if mark c v then decide (((c.adj v).map (port c v)).Nodup)
    else (c.adj v).all (fun w => decide (port c v w = 0)))

def acceptCase (c : Case) : Bool :=
  (List.finRange c.n).all (incidentOK c) && decide (2 ≤ c.exponent) &&
  decide (c.witness.length = 2^c.exponent) &&
  cycleOK (truncatedGraph (graph c) (mark c) (port c)) c.witness

theorem nodup_map_inj {α β : Type*} {L : List α} {f : α → β}
    (h : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (he : f x = f y) : x=y := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hx|hx <;> rcases List.mem_cons.mp hy with hy|hy
    · exact hx.trans hy.symm
    · exact False.elim (h.1 (List.mem_map.mpr ⟨y,hy,he.symm.trans (congrArg f hx)⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨x,hx,he.trans (congrArg f hy)⟩))
    · exact ih h.2 hx hy

theorem incidentOK_sound (c : Case)
    (hc : (List.finRange c.n).all (incidentOK c) = true) :
    (∀ v w, (graph c).Adj v w ↔ w ∈ c.adj v) ∧
    portsOK (graph c) (mark c) (port c) := by
  have hc' (v : Fin c.n) : incidentOK c v = true :=
    List.all_eq_true.mp hc v (by simp)
  have hi (v : Fin c.n) :
      (c.adj v).all (fun w => decide (v ≠ w ∧ v ∈ c.adj w)) = true ∧
      (if mark c v then decide (((c.adj v).map (port c v)).Nodup)
      else (c.adj v).all (fun w => decide (port c v w = 0))) = true := by
    simpa only [incidentOK,Bool.and_eq_true] using hc' v
  have hA (v w : Fin c.n) : (graph c).Adj v w ↔ w ∈ c.adj v := by
    constructor
    · exact fun h => h.2.1
    · intro h
      have hh := (hi v).1
      have hp := of_decide_eq_true (List.all_eq_true.mp hh w h)
      exact ⟨hp.1,h,hp.2⟩
  refine ⟨hA,?_,?_⟩
  · intro v hv x y hx hy he
    have hh := (hi v).2
    simp only [hv,ite_true,decide_eq_true_eq] at hh
    exact nodup_map_inj hh ((hA v x).mp hx) ((hA v y).mp hy) he
  · intro v hv w hw
    have hh := (hi v).2
    simp only [hv,Bool.false_eq_true,ite_false] at hh
    exact of_decide_eq_true (List.all_eq_true.mp hh w ((hA v w).mp hw))

def Covered (c : Case) : Prop :=
  (∀ v w, (graph c).Adj v w ↔ w ∈ c.adj v) ∧ portsOK (graph c) (mark c) (port c) ∧
    2 ≤ c.exponent ∧ ∃ W : List (Fin c.n × Fin 3),
      CycleWord (truncatedGraph (graph c) (mark c) (port c)).Adj W ∧ W.length=2^c.exponent

theorem acceptCase_sound (c : Case) (h : acceptCase c = true) : Covered c := by
  simp only [acceptCase,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,he⟩,hl⟩,hc⟩ := h
  exact ⟨(incidentOK_sound c hp).1,(incidentOK_sound c hp).2,he,
    c.witness,cycleOK_sound _ _ hc,hl⟩

theorem batch_sound (xs : List Case) (h : xs.all acceptCase = true) :
    ∀ c ∈ xs, Covered c :=
  fun c hc => acceptCase_sound c (List.all_eq_true.mp h c hc)

#print axioms batch_sound
end TriangleLift.Reflection.Batch