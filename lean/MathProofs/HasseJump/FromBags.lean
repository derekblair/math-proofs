import MathProofs.HasseJump.ScheduleCost
import MathProofs.HasseJump.VertexOrder

/-! # Binary optimization from a supplied rooted decomposition -/
namespace HasseJump.ForestSchedule
open HasseTreedepth Param Finset

abbrev Raw := Poset × Data × Binary.Matrix

def Represents (q : Raw) {t : ℕ} (D : Decomposition (HasseAdj q.1.code.rel) t) : Prop :=
  ∃ (e : D.Node ↪ ℕ) (nodes : List D.Node), (∀ i, i ∈ nodes) ∧
    q.2.1.1 = (List.finRange q.1.code.N).map (fun x => e (D.home x)) ∧
    (∀ i j, entry q.2.1.2.1 (e i) (e j) = true ↔ D.forest.parent i = some j) ∧
    q.2.1.2.2 = nodes.map e

abbrev Input := {q : Raw // ∃ (t : ℕ) (D : Decomposition (HasseAdj q.1.code.rel) t), Represents q D}
instance : Code Input := Code.via Subtype.val Subtype.val_injective

def prepare (x : Input) : Binary.Job :=
  (⟨(x.val.1,(build x.val.2.1).2), by
    obtain ⟨t,D,e,nodes,tot,homes,edges,ids⟩ := x.property
    obtain ⟨F,S,hs,_,he⟩ := build_correct D e nodes tot _ homes edges ids
    exact ⟨F.parent,S,hs,congrArg Prod.snd he,fun a b h =>
      F.comparable a b (Or.inl ((coversB_eq_true _).mp h))⟩⟩, x.val.2.2)

def solve (x : Input) := Binary.vertices (prepare x)

theorem solve_correct (x : Input) :
    let P := x.val.1.code
    ∃ w ∈ exts P.rel univ, solve x = w.map Fin.val ∧
      ∀ z ∈ exts P.rel univ, bumpWeight P.rel (Binary.scores P.N x.val.2.2) z ≤
        bumpWeight P.rel (Binary.scores P.N x.val.2.2) w :=
  Binary.vertices_correct (prepare x)

theorem pts_prepare {M : CostModel} : PTS M prepare := by
  have raw : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  exact ((raw.fst'.pair (raw.snd'.fst'.comp pts_build).snd').pair raw.snd'.snd').recode fun _ => rfl

theorem solve_time (M : CostModel) :
    ∃ (time : Input → ℕ) (C E : ℕ), M.Runs solve time ∧
      ∀ (x : Input) {t : ℕ} (D : Decomposition (HasseAdj x.val.1.code.rel) t),
        Represents x.val D →
        time x ≤ C * ((Q (D.height * (t+1) - 1 + 2) + 1) * (csize x + 1)) ^ E := by
  obtain ⟨⟨tp,hrp,A,a,ha⟩,hz⟩ := pts_prepare (M := M)
  obtain ⟨B,b,hb⟩ := hz.add (PolyIn.const 1)
  obtain ⟨tr,C,e,hrr,hr⟩ := Binary.vertices_time M
  have run := M.comp hrp hrr
  refine ⟨_, A + C * B ^ e, a + (b + 1) * e, run, ?_⟩
  intro x t D rep
  obtain ⟨f,nodes,tot,homes,edges,ids⟩ := rep
  obtain ⟨F,S,hs,hf,he⟩ := build_correct D f nodes tot _ homes edges ids
  have hd : orderDepth (prepare x).1 ≤ D.height * (t+1) - 1 :=
    depth_of_decomposition (prepareOrder (prepare x).1) D hs hf (congrArg Prod.snd he)
  let n := csize x + 1
  let q := Q (D.height * (t+1) - 1 + 2) + 1
  let w := q * n
  have hn : n ≤ w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hq : Q (orderDepth (prepare x).1 + 2) + 1 ≤ w :=
    (Nat.add_le_add_right (Q_mono (Nat.add_le_add_right hd 2)) 1).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hw : 1 ≤ w := Nat.le_trans (Nat.succ_pos _) hn
  have h1 : tp x ≤ A * w ^ (a + (b + 1) * e) :=
    (ha x).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn a).trans
      (Nat.pow_le_pow_right hw (by omega))))
  have h2 : (Q (orderDepth (prepare x).1 + 2) + 1) * (csize (prepare x) + 1) ≤ B * w ^ (b+1) := by
    calc
      _ ≤ w * (B * w ^ b) := Nat.mul_le_mul hq ((hb x).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn b)))
      _ = _ := by ring
  rw [add_mul]
  refine Nat.add_le_add h1 ((hr _).trans ?_)
  calc
    _ ≤ C * (B * w ^ (b + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = C * B ^ e * w ^ ((b + 1) * e) := by rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (Nat.le_add_left _ _))
end HasseJump.ForestSchedule
