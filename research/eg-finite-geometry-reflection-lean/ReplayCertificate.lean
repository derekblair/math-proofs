
import PathPatch

namespace TriangleLift.Reflection

def lineEdges {V : Type*} : List V → List (Sym2 V)
  | a::b::L => Sym2.mk a b :: lineEdges (b::L)
  | _ => []

def cycleEdges {V : Type*} (L : List V) : List (Sym2 V) :=
  match L.getLast?, L.head? with
  | some a, some b => Sym2.mk a b :: lineEdges L
  | _, _ => lineEdges L

theorem mem_lineEdges {V : Type*} (L : List V) (e : Sym2 V) :
    e ∈ lineEdges L ↔ walkEdge L e := by
  induction L with
  | nil => simp [lineEdges,walkEdge]
  | cons a L ih =>
    cases L with
    | nil => simp [lineEdges,walkEdge]
    | cons b L => simp [lineEdges,walkEdge,ih,eq_comm]

theorem mem_cycleEdges {V : Type*} (L : List V) (e : Sym2 V) :
    e ∈ cycleEdges L ↔ cyclicEdge L e := by
  cases hp : L.getLast? <;> cases hq : L.head? <;>
    simp [cycleEdges,cyclicEdge,seam,mem_lineEdges,hp,hq, eq_comm,or_comm]

abbrev Vertex (n : ℕ) := Fin n

def cycleOK {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List V) : Bool :=
  decide (3 ≤ L.length) && decide L.Nodup && decide (L.IsChain G.Adj) &&
    (match L.getLast?,L.head? with
    | some a,some b => decide (G.Adj a b)
    | _,_ => false)

theorem cycleOK_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List V) (h : cycleOK G L = true) : CycleWord G.Adj L := by
  simp only [cycleOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hn⟩,hc⟩,hclose⟩ := h
  refine ⟨hl,hn,hc,?_⟩
  intro a ha b hb
  rw [Option.mem_def] at ha hb
  rw [ha,hb] at hclose
  exact of_decide_eq_true hclose

structure MaskState (n : ℕ) where
  verts : Finset (Vertex n)
  edges : Finset (Sym2 (Vertex n))
  length : ℕ
  marks : ℕ

structure Step (n : ℕ) where
  face : List (Vertex n)
  a : Vertex n
  b : Vertex n
  internal : List (Vertex n)

structure Certificate (n : ℕ) where
  base : List (Vertex n)
  steps : List (Step n)
  exponent : ℕ

def seed {n : ℕ} (M : Vertex n → Bool) (L : List (Vertex n)) : MaskState n :=
  ⟨L.toFinset,(cycleEdges L).toFinset,L.length,L.countP M⟩

def stepOK {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (s : MaskState n) (t : Step n) : Bool :=
  let P := pathWord t.a t.b t.internal
  cycleOK G t.face && decide P.Nodup &&
    decide (s.verts ∩ t.face.toFinset = P.toFinset) &&
    decide (s.edges ∩ (cycleEdges t.face).toFinset = (lineEdges P).toFinset)

def update {n : ℕ} (M : Vertex n → Bool) (s : MaskState n) (t : Step n) : MaskState n :=
  let P := pathWord t.a t.b t.internal
  ⟨(s.verts ∪ t.face.toFinset) \ t.internal.toFinset,
   (s.edges ∪ (cycleEdges t.face).toFinset) \ (lineEdges P).toFinset,
   s.length + t.face.length - 2*(t.internal.length+1),
   s.marks + t.face.countP M - 2*t.internal.countP M
     - (if M t.a then 1 else 0) - (if M t.b then 1 else 0)⟩

def Valid {n : ℕ} (G : SimpleGraph (Vertex n)) (M : Vertex n → Bool) (s : MaskState n) : Prop :=
  PathPatch G M (↑s.verts) (↑s.edges) s.length s.marks

theorem seed_valid {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (L : List (Vertex n)) (h : cycleOK G L = true) :
    Valid G M (seed M L) := by
  have hV : (↑(seed M L).verts : Set (Vertex n)) = {v | v ∈ L} := by
    ext x
    exact List.mem_toFinset
  have hE : (↑(seed M L).edges : Set (Sym2 (Vertex n))) = {e | cyclicEdge L e} := by
    ext e
    exact List.mem_toFinset.trans (mem_cycleEdges L e)
  unfold Valid
  rw [hV,hE]
  exact PathPatch.single L (cycleOK_sound G L h)

theorem update_valid {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (s : MaskState n) (t : Step n)
    (hv : Valid G M s) (ht : stepOK G s t = true) : Valid G M (update M s t) := by
  simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hc,hP⟩,hV⟩,hE⟩ := ht
  have hVI (v : Vertex n) :
      (v ∈ (↑s.verts : Set (Vertex n)) ∧ v ∈ t.face) ↔ v ∈ pathWord t.a t.b t.internal := by
    change (v ∈ s.verts ∧ v ∈ t.face) ↔ _
    rw [← List.mem_toFinset (l:=t.face),← Finset.mem_inter,hV,List.mem_toFinset]
  have hEI (e : Sym2 (Vertex n)) :
      (e ∈ (↑s.edges : Set (Sym2 (Vertex n))) ∧ cyclicEdge t.face e) ↔
        walkEdge (pathWord t.a t.b t.internal) e := by
    change (e ∈ s.edges ∧ cyclicEdge t.face e) ↔ _
    rw [← mem_cycleEdges,← List.mem_toFinset,← Finset.mem_inter,hE,List.mem_toFinset,mem_lineEdges]
  have tt := PathPatch.glue hv t.face (cycleOK_sound G t.face hc) t.a t.b t.internal hP hVI hEI
  have HV : (↑(update M s t).verts : Set (Vertex n)) =
      {a | (a ∈ (↑s.verts : Set (Vertex n)) ∨ a ∈ t.face) ∧ a ∉ t.internal} := by
    ext a
    simp [update]
  have HE : (↑(update M s t).edges : Set (Sym2 (Vertex n))) =
      {e | (e ∈ (↑s.edges : Set (Sym2 (Vertex n))) ∨ cyclicEdge t.face e) ∧
        ¬ walkEdge (pathWord t.a t.b t.internal) e} := by
    ext e
    simp [update,mem_lineEdges,mem_cycleEdges]
  unfold Valid
  rw [HV,HE]
  exact tt

end TriangleLift.Reflection

namespace TriangleLift.Reflection

def replay {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) : MaskState n → List (Step n) → Option (MaskState n)
  | s, [] => some s
  | s, t::ts => if stepOK G s t then replay G M (update M s t) ts else none

theorem replay_valid {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (ts : List (Step n)) (s q : MaskState n)
    (hs : Valid G M s) (hr : replay G M s ts = some q) : Valid G M q := by
  induction ts generalizing s with
  | nil =>
    have he : s=q := Option.some.inj hr
    exact he ▸ hs
  | cons t ts ih =>
    unfold replay at hr
    split at hr
    · rename_i ht
      exact ih _ (update_valid G M s t hs ht) hr
    · contradiction

def portsOK {n : ℕ} (G : SimpleGraph (Vertex n)) (M : Vertex n → Bool)
    (port : Vertex n → Vertex n → Fin 3) : Prop :=
  (∀ v, M v = true → ∀ x y, G.Adj v x → G.Adj v y → port v x = port v y → x = y) ∧
  (∀ v, M v = false → ∀ w, G.Adj v w → port v w = 0)

instance {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (port : Vertex n → Vertex n → Fin 3) :
    Decidable (portsOK G M port) := by
  unfold portsOK
  infer_instance

def accept {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (port : Vertex n → Vertex n → Fin 3) (c : Certificate n) : Bool :=
  cycleOK G c.base && decide (portsOK G M port) && decide (2 ≤ c.exponent) &&
    (match replay G M (seed M c.base) c.steps with
    | none => false
    | some q => decide (q.length + q.marks ≤ 2^c.exponent) &&
      decide (2^c.exponent ≤ q.length + 2*q.marks))

/-- Accepted finite certificate implies an actual simple lifted cycle of length
exactly 2^exponent in the supplied finite truncated graph. -/
theorem accept_sound {n : ℕ} (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj]
    (M : Vertex n → Bool) (port : Vertex n → Vertex n → Fin 3) (c : Certificate n)
    (h : accept G M port c = true) :
    2 ≤ c.exponent ∧ ∃ W : List (Vertex n × Fin 3),
      CycleWord (truncatedGraph G M port).Adj W ∧ W.length = 2^c.exponent := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hports⟩,hex⟩,hh⟩ := h
  split at hh
  · contradiction
  · rename_i q hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hvalid : Valid G M q := replay_valid G M c.steps (seed M c.base) q (seed_valid G M c.base hb) hq
    let k := 2^c.exponent - (q.length + q.marks)
    have hk : k ≤ q.marks := by dsimp [k]; omega
    obtain ⟨W,hW,hWL⟩ := PathPatch.lift hvalid port
      (fun v h {x y} => hports.1 v h x y)
      (fun v h {w} => hports.2 v h w) k hk
    exact ⟨hex,W,hW,by dsimp [k] at hWL; omega⟩

#print axioms accept_sound
end TriangleLift.Reflection

