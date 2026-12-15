import MathProofs.PolyspacePoset.Tables

/-! The subset iterator keeps the masks and three return buffers live
for the *entire* scan. A child never overwrites a retained buffer.
A rejected candidate consumes the same probe and movement pass.
Only one candidate and one child workspace are live at a time. -/

namespace PolyspacePoset.Serial

open Machine Finset

def probes (n : ℕ) : ℕ → Plan
  | 0 => .strip (move n)
  | k+1 => .reuse (probes n k) (probes n k)

def frame (n q : ℕ) : Plan :=
  .keep (.strip ((q+1)*control n)) (probes n q)

theorem probes_cost (n q : ℕ) :
    (probes n q).cost.time = move n*2^q ∧ (probes n q).cost.live = move n := by
  induction q with
  | zero => simp [probes,Plan.cost,fixed]
  | succ q ih =>
    simp only [probes,Plan.cost,Machine.reuse,ih.1,ih.2,max_self,pow_succ,
      Nat.mul_two,Nat.mul_add,and_self]

theorem frame_paid {n q : ℕ} (h : q ≤ n) : Paid (ceiling n) (frame n q) (scanCost q) := by
  have a := Nat.mul_le_mul_right (control n) (show q+1 ≤ n+4 by omega)
  have p := Nat.le_mul_of_pos_right ((n+4)*control n) (by positivity : 0 < 2^q)
  simp only [Paid,frame,Plan.cost,together,fixed,(probes_cost n q).1,(probes_cost n q).2,
    scanCost,ceiling,Nat.mul_one]
  simp only [Nat.add_mul,one_mul] at a p ⊢
  constructor <;> omega

variable {α β γ : Type} {n q : ℕ} {v : β → γ}

def framed (n q : ℕ) (r : Run β) : Run β :=
  ⟨r.out,.keep (frame n q) r.log⟩

def follow (a b : Run β) : Run β := ⟨b.out,.reuse a.log b.log⟩

theorem framed_start {a : Run β} {x : Job γ} (h : q ≤ n) (s : Sim (ceiling n) a x v) :
    Sim (ceiling n) (framed n q a) (start q x) v :=
  ⟨s.1,(frame_paid h).keep s.2⟩

/-- The control block is outside the reused area. It need only be
counted once, including while the children's scratch is occupied. -/
theorem framed_follow {a b : Run β} {x : Job γ} {y : γ} {d : Cost}
    (h : q ≤ n) (s : Sim (ceiling n) (framed n q a) x v)
    (e : v b.out = y) (t : Paid (ceiling n) b.log d) :
    Sim (ceiling n) (framed n q (follow a b))
      ⟨y,Machine.reuse x.cost (together unit d)⟩ v := by
  refine ⟨e,?_⟩
  have z : (frame n q).cost.live ≤ ceiling n := by
    simpa only [scanCost,Nat.mul_one] using (frame_paid h).2
  have u := s.2
  simp only [Paid,framed,follow,Plan.cost,together,Machine.reuse,unit,Nat.mul_add,
    Nat.mul_one] at u t ⊢
  constructor
  · omega
  · rw [← Nat.add_max_add_left]
    exact max_le (u.2.trans (Nat.mul_le_mul_left _ (le_max_left ..)))
      ((Nat.add_le_add z t.2).trans (by
        simpa only [Nat.one_mul,Nat.mul_add,Nat.mul_one] using
          Nat.mul_le_mul_left (ceiling n) (le_max_right x.cost.live (1+d.live))))

def visit (step : List α → β → β) : List α → List α → β → β
  | [], l, b => step l b
  | x::xs, l, b => visit step xs (x::l) (visit step xs l b)

variable [DecidableEq α]

theorem visits {ys l : List α} {Q L : Finset α}
    (hn : ys.Nodup) (sub : ys.toFinset ⊆ Q) (he : Enumerates l L) (hl : L ⊆ Q)
    (dis : Disjoint ys.toFinset L)
    (P : β → γ → Prop) (f : List α → β → β) (g : Finset α → γ → γ)
    (h : ∀ t T, Enumerates t T → T ⊆ Q → ∀ a b, P a b → P (f t a) (g T b))
    {a : β} {b : γ} (ab : P a b) :
    P (visit f ys l a) (scan g ys L b) := by
  induction ys generalizing l L a b with
  | nil => exact h l L he hl a b ab
  | cons x ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,insert_subset_iff] at sub
    rw [List.toFinset_cons,disjoint_insert_left] at dis
    have e : Enumerates (x::l) (insert x L) := by
      apply enumerate_of_mem
      · exact List.nodup_cons.mpr ⟨fun m => dis.1 (he.mem.mp m),he.nodup⟩
      · intro y; simp only [List.mem_cons,mem_insert,he.mem]
    have d : Disjoint ys.toFinset (insert x L) :=
      disjoint_insert_right.mpr ⟨by simpa using fresh,dis.2⟩
    rw [visit,scan]
    exact ih nd sub.2 e (insert_subset sub.1 hl) d (ih nd sub.2 he hl dis.2 ab)

variable [PartialOrder α] [DecidableLT α]

def search (n : ℕ) (c : Compare α) (xs r : List α) (d : ℕ)
    (step : List α → Run β → Run β) (a : Run β) : Run β :=
  let ys := xs.filter (contains c r)
  framed n r.length (visit (fun l b => if accepts c r d l then step l b else b) ys [] a)

theorem search_sim {r : List α} {Q : Finset α} (er : Enumerates r Q)
    (c : Compare α) {xs : List α} (hn : xs.Nodup) (d : ℕ)
    {f : List α → Run β → Run β} {g : Finset α → Job γ → Job γ}
    (h : ∀ l L, Enumerates l L → Ideal Q L d → ∀ a b,
      Sim (ceiling n) (framed n Q.card a) b v →
      Sim (ceiling n) (framed n Q.card (f l a)) (g L b) v)
    {a : Run β} {b : Job γ} (ab : Sim (ceiling n) (framed n Q.card a) b v) :
    Sim (ceiling n) (search n c xs r d f a) (sweep xs Q d g b) v := by
  have eq : contains c r = fun x => decide (x ∈ Q) := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [contains_eq,er.mem])
  have sub : (xs.filter (fun x => decide (x ∈ Q))).toFinset ⊆ Q :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp m)).2
  simp only [search,sweep,er.length,eq]
  apply visits (hn.filter _) sub (l := []) (L := ∅) (by rfl)
    (empty_subset _) (disjoint_empty_right _)
    (fun a b => Sim (ceiling n) (framed n Q.card a) b v) _ _ _ ab
  intro l L e hl a b s
  simp only [accepts_eq c e er]
  split
  next ht => exact h l L e ⟨hl,ht.1,ht.2⟩ a b s
  next => exact s

end PolyspacePoset.Serial
