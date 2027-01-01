import MathProofs.Erdos151.Small
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! An induced even cycle in a triangle-free cubic link of size at most
twelve. If there is no square, two of twelve paths of length three
from a root must end together, giving a hexagon. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {p : V}

theorem link_degree (F : SimpleGraph V) (p u : V) :
    (neighborsIn F (neighborsIn F univ p) u).card = codegree F p u := by
  unfold codegree
  congr 1
  ext z
  simp [mem_neighbors]

def Cubic (F : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, F.Adj a b → codegree F a b = 3

structure Wheel (F : SimpleGraph V) (p : V) where
  rim : Finset V
  succ : V → V
  col : V → Bool
  start : rim.Nonempty
  center : ∀ a ∈ rim, F.Adj p a
  step : ∀ a ∈ rim, succ a ∈ rim ∧ F.Adj a (succ a) ∧ col a ≠ col (succ a)
  induced : ∀ a ∈ rim, ∀ b ∈ rim, F.Adj a b → succ a = b ∨ succ b = a
  directed : ∀ a ∈ rim, succ (succ a) ≠ a
  around : ∀ a ∈ rim, ∃ b ∈ rim, F.Adj a b ∧ b ≠ succ a

omit [Fintype V] in
theorem wheel_of_embedding {k : ℕ} (f : Fin k → V) (s t : Fin k → Fin k)
    (c : Fin k → Bool) (i : Fin k)
    (inj : Function.Injective f) (center : ∀ j, F.Adj p (f j))
    (step : ∀ j, F.Adj (f j) (f (s j))) (alt : ∀ j, c j ≠ c (s j))
    (pre : ∀ j, s (t j) = j ∧ t j ≠ s j)
    (dir : ∀ j, s (s j) ≠ j)
    (ind : ∀ j l, F.Adj (f j) (f l) → s j = l ∨ s l = j) :
    Nonempty (Wheel F p) := by
  let _ : Nonempty (Fin k) := ⟨i⟩
  let h := Function.invFun f
  have back (j) : h (f j) = j := Function.leftInverse_invFun inj j
  refine ⟨⟨univ.image f,fun a => f (s (h a)),fun a => c (h a),
    ⟨f i,mem_image_of_mem _ (mem_univ _)⟩,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact center j
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    rw [back,back]
    exact ⟨mem_image_of_mem _ (mem_univ _),step j,alt j⟩
  · intro a ha b hb e
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    rw [back,back]
    exact (ind j l e).imp (congrArg f) (congrArg f)
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    rw [back,back]
    exact inj.ne (dir j)
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    have e := (step (t j)).symm
    rw [(pre j).1] at e
    rw [back]
    exact ⟨f (t j),mem_image_of_mem _ (mem_univ _),e,inj.ne (pre j).2⟩

omit [Fintype V] in
theorem wheel_four {a b c d : V} (pa : F.Adj p a) (pb : F.Adj p b)
    (pc : F.Adj p c) (pd : F.Adj p d)
    (ab : F.Adj a b) (bc : F.Adj b c) (cd : F.Adj c d) (da : F.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) (nac : ¬ F.Adj a c) (nbd : ¬ F.Adj b d) :
    Nonempty (Wheel F p) := by
  apply wheel_of_embedding ![a,b,c,d] ![1,2,3,0] ![3,0,1,2] ![true,false,true,false] 0
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ab.ne h).elim | exact (bc.ne h).elim | exact (cd.ne h).elim | exact (da.ne h).elim | exact (ac h).elim | exact (bd h).elim | exact (ab.ne h.symm).elim | exact (bc.ne h.symm).elim | exact (cd.ne h.symm).elim | exact (da.ne h.symm).elim | exact (ac h.symm).elim | exact (bd h.symm).elim
  · intro i; fin_cases i <;> first | exact pa | exact pb | exact pc | exact pd
  · intro i; fin_cases i <;> first | exact ab | exact bc | exact cd | exact da
  · decide
  · decide
  · decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | exact (h.ne rfl).elim | exact (nac h).elim | exact (nac h.symm).elim | exact (nbd h).elim | exact (nbd h.symm).elim


omit [Fintype V] in
theorem wheel_six {a b c d e f : V}
    (pa : F.Adj p a) (pb : F.Adj p b) (pc : F.Adj p c)
    (pd : F.Adj p d) (pe : F.Adj p e) (pf : F.Adj p f)
    (ab : F.Adj a b) (bc : F.Adj b c) (cd : F.Adj c d)
    (de : F.Adj d e) (ef : F.Adj e f) (fa : F.Adj f a)
    (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f)
    (ce : c ≠ e) (cf : c ≠ f) (df : d ≠ f)
    (nac : ¬ F.Adj a c) (nad : ¬ F.Adj a d) (nae : ¬ F.Adj a e)
    (nbd : ¬ F.Adj b d) (nbe : ¬ F.Adj b e) (nbf : ¬ F.Adj b f)
    (nce : ¬ F.Adj c e) (ncf : ¬ F.Adj c f) (ndf : ¬ F.Adj d f) :
    Nonempty (Wheel F p) := by
  apply wheel_of_embedding ![a,b,c,d,e,f] ![1,2,3,4,5,0] ![5,0,1,2,3,4]
    ![true,false,true,false,true,false] 0
  · intro i j h
    fin_cases i <;> fin_cases j
    rfl
    exact (ab.ne h).elim
    exact (ac h).elim
    exact (ad h).elim
    exact (ae h).elim
    exact (fa.ne h.symm).elim
    exact (ab.ne h.symm).elim
    rfl
    exact (bc.ne h).elim
    exact (bd h).elim
    exact (be h).elim
    exact (bf h).elim
    exact (ac h.symm).elim
    exact (bc.ne h.symm).elim
    rfl
    exact (cd.ne h).elim
    exact (ce h).elim
    exact (cf h).elim
    exact (ad h.symm).elim
    exact (bd h.symm).elim
    exact (cd.ne h.symm).elim
    rfl
    exact (de.ne h).elim
    exact (df h).elim
    exact (ae h.symm).elim
    exact (be h.symm).elim
    exact (ce h.symm).elim
    exact (de.ne h.symm).elim
    rfl
    exact (ef.ne h).elim
    exact (fa.ne h).elim
    exact (bf h.symm).elim
    exact (cf h.symm).elim
    exact (df h.symm).elim
    exact (ef.ne h.symm).elim
    rfl
  · intro i; fin_cases i
    exact pa
    exact pb
    exact pc
    exact pd
    exact pe
    exact pf
  · intro i; fin_cases i
    exact ab
    exact bc
    exact cd
    exact de
    exact ef
    exact fa
  · decide
  · decide
  · decide
  · intro i j e
    fin_cases i <;> fin_cases j
    exact (e.ne rfl).elim
    decide
    exact (nac e).elim
    exact (nad e).elim
    exact (nae e).elim
    decide
    decide
    exact (e.ne rfl).elim
    decide
    exact (nbd e).elim
    exact (nbe e).elim
    exact (nbf e).elim
    exact (nac e.symm).elim
    decide
    exact (e.ne rfl).elim
    decide
    exact (nce e).elim
    exact (ncf e).elim
    exact (nad e.symm).elim
    exact (nbd e.symm).elim
    decide
    exact (e.ne rfl).elim
    decide
    exact (ndf e).elim
    exact (nae e.symm).elim
    exact (nbe e.symm).elim
    exact (nce e.symm).elim
    decide
    exact (e.ne rfl).elim
    decide
    decide
    exact (nbf e.symm).elim
    exact (ncf e.symm).elim
    exact (ndf e.symm).elim
    decide
    exact (e.ne rfl).elim

theorem Core.link_triangle (core : Core G F) (hk : G.CliqueFree 4) (p : V) :
    TriangleFreeOn F (neighborsIn F univ p) := by
  let L := neighborsIn F univ p
  have sub : L ⊆ neighborsIn G univ p := fun _ h =>
    mem_neighbors.mpr ⟨mem_univ _,core.1 (mem_neighbors.mp h).2⟩
  intro a b c ha hb hc ab ac bc
  exact (neighborhood_free G hk univ p).1 (sub ha) (sub hb) (sub hc)
    (core.1 ab) (core.1 ac) (core.1 bc)

theorem Core.link_size (core : Core G F) (bd : Bounded G) (p : V) :
    (neighborsIn F univ p).card ≤ 12 :=
  (card_le_card (show neighborsIn F univ p ⊆ neighborsIn G univ p from fun _ h =>
    mem_neighbors.mpr ⟨mem_univ _,core.1 (mem_neighbors.mp h).2⟩)).trans (bd p)

/-- Count nonreturning paths of length three from a fixed link vertex. -/
theorem has_wheel (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (cub : Cubic F) {a : V} (pa : F.Adj p a) : Nonempty (Wheel F p) := by
  by_contra none
  let L := neighborsIn F univ p
  let N := neighborsIn F L
  have tf := core.link_triangle hk p
  have one {i j k l : V} (hi : i ∈ L) (hj : j ∈ L) (hk' : k ∈ L) (hl : l ∈ L)
      (ij : F.Adj i j) (jk : F.Adj j k) (kl : F.Adj k l) (li : F.Adj l i)
      (ne : i ≠ k) : j = l := by
    by_contra jl
    exact none (wheel_four (mem_neighbors.mp hi).2 (mem_neighbors.mp hj).2
      (mem_neighbors.mp hk').2 (mem_neighbors.mp hl).2 ij jk kl li ne jl
      (tf hj hi hk' ij.symm jk) (tf hi hj hl ij li.symm))
  have sz (i) (hi : i ∈ L) : (N i).card = 3 :=
    (link_degree F p i).trans (cub (mem_neighbors.mp hi).2)
  have ha : a ∈ L := mem_neighbors.mpr ⟨mem_univ _,pa⟩
  let kids := fun b => (N b).erase a
  let ends := fun b c => (N c).erase b
  let walk := fun b => (kids b).biUnion (ends b)
  have kc (b) (hb : b ∈ N a) : (kids b).card = 2 := by
    obtain ⟨bl,ab⟩ := mem_neighbors.mp hb
    unfold kids
    rw [card_erase_of_mem (show a ∈ N b from mem_neighbors.mpr ⟨ha,ab.symm⟩),sz b bl]
  have wc (b) (hb : b ∈ N a) : (walk b).card = 4 := by
    obtain ⟨bl,ab⟩ := mem_neighbors.mp hb
    have ec (c) (hc : c ∈ kids b) : (ends b c).card = 2 := by
      obtain ⟨cl,bc⟩ := mem_neighbors.mp (mem_erase.mp hc).2
      unfold ends
      rw [card_erase_of_mem (show b ∈ N c from mem_neighbors.mpr ⟨bl,bc.symm⟩),sz c cl]
    have dis : (↑(kids b) : Set V).PairwiseDisjoint (ends b) := by
      intro c hc e he ne
      apply disjoint_left.mpr
      intro d hd hd'
      obtain ⟨cl,bc⟩ := mem_neighbors.mp (mem_erase.mp hc).2
      obtain ⟨el,be⟩ := mem_neighbors.mp (mem_erase.mp he).2
      obtain ⟨db,md⟩ := mem_erase.mp hd
      obtain ⟨dl,cd⟩ := mem_neighbors.mp md
      have ed := (mem_neighbors.mp (mem_erase.mp hd').2).2
      exact ne (one bl cl dl el bc cd ed.symm be.symm db.symm)
    unfold walk
    rw [card_biUnion dis,sum_congr rfl ec,sum_const,kc b hb]
    rfl
  have outer {b c d : V} (hb : b ∈ N a) (hc : c ∈ kids b) (hd : d ∈ ends b c) :
      d ∈ L \ insert a (N a) := by
    obtain ⟨bl,ab⟩ := mem_neighbors.mp hb
    obtain ⟨ca,mc⟩ := mem_erase.mp hc
    obtain ⟨cl,bc⟩ := mem_neighbors.mp mc
    obtain ⟨db,md⟩ := mem_erase.mp hd
    obtain ⟨dl,cd⟩ := mem_neighbors.mp md
    refine mem_sdiff.mpr ⟨dl,fun k => ?_⟩
    rcases mem_insert.mp k with rfl | m
    · exact tf bl ha cl ab.symm bc cd.symm
    · exact db (one ha dl cl bl (mem_neighbors.mp m).2 cd.symm bc.symm ab.symm ca.symm)
  have dis : (↑(N a) : Set V).PairwiseDisjoint walk := by
    intro b hb f hf bf
    apply disjoint_left.mpr
    intro d h k
    obtain ⟨c,hc,hcd⟩ := mem_biUnion.mp h
    obtain ⟨e,he,hed⟩ := mem_biUnion.mp k
    have out := (mem_sdiff.mp (outer hb hc hcd)).2
    obtain ⟨bl,ab⟩ := mem_neighbors.mp hb
    obtain ⟨fl,af⟩ := mem_neighbors.mp hf
    obtain ⟨ca,mc⟩ := mem_erase.mp hc
    obtain ⟨cl,bc⟩ := mem_neighbors.mp mc
    obtain ⟨ea,me⟩ := mem_erase.mp he
    obtain ⟨el,fe⟩ := mem_neighbors.mp me
    obtain ⟨db,md⟩ := mem_erase.mp hcd
    obtain ⟨df,md'⟩ := mem_erase.mp hed
    obtain ⟨dl,cd⟩ := mem_neighbors.mp md
    have ed := (mem_neighbors.mp md').2
    have ce : c ≠ e := fun eq => bf
      (one ha bl cl fl ab bc (eq.symm ▸ fe.symm) af.symm ca.symm)
    have ad : a ≠ d := fun eq => out (mem_insert.mpr (.inl eq.symm))
    have nad : ¬ F.Adj a d := fun h => out (mem_insert_of_mem (mem_neighbors.mpr ⟨dl,h⟩))
    have nbe : ¬ F.Adj b e := fun h => bf (one ha bl el fl ab h fe.symm af.symm ea.symm)
    have ncf : ¬ F.Adj c f := fun h => bf (one ha bl cl fl ab bc h af.symm ca.symm)
    exact none (wheel_six pa (mem_neighbors.mp bl).2 (mem_neighbors.mp cl).2
      (mem_neighbors.mp dl).2 (mem_neighbors.mp el).2 (mem_neighbors.mp fl).2
      ab bc cd ed.symm fe.symm af.symm
      ca.symm ad ea.symm db.symm (fun h => tf ha bl fl ab af (h.symm ▸ fe.symm)) bf
      ce (fun h => tf ha bl fl ab af (h ▸ bc)) df
      (tf bl ha cl ab.symm bc) nad (tf fl ha el af.symm fe) (tf cl bl dl bc.symm cd)
      nbe (tf ha bl fl ab af) (tf dl cl el cd.symm ed.symm) ncf (tf el dl fl ed fe.symm))
  have sub : (N a).biUnion walk ⊆ L \ insert a (N a) := by
    intro d h
    obtain ⟨b,hb,w⟩ := mem_biUnion.mp h
    obtain ⟨c,hc,hd⟩ := mem_biUnion.mp w
    exact outer hb hc hd
  have n := card_le_card sub
  have m : insert a (N a) ⊆ L := insert_subset ha (filter_subset _ _)
  have na : a ∉ N a := fun h => (mem_neighbors.mp h).2.ne rfl
  rw [card_biUnion dis,sum_congr rfl wc,sum_const,card_sdiff_of_subset m,
    card_insert_of_notMem na,sz a ha] at n
  have bound : L.card ≤ 12 := core.link_size bd p
  norm_num at n
  omega

end Erdos151
