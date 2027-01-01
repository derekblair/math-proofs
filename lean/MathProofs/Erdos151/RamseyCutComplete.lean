import MathProofs.Erdos151.RamseyCutSearch

/-! A numbering of the inner graph forces the actual neighborhood
rows to appear in the search. The pair test and the final test both
follow from the same bound for a missed independent set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

variable {V : Type*} {G : SimpleGraph V} {S I W : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {k d t : ℕ}

theorem missed (h : Thin G S (k+1)) (m : v ∈ S)
    (sub : I ⊆ dual G S v) (ind : Independent G I) (u : W ⊆ neighborsIn G S v)
    (avoid : ∀ w ∈ W, Disjoint I (neighborsIn G (dual G S v) w)) :
    I.card + W.card ≤ k+1 := by
  have keep (x) (i : x ∈ I) : label G S v x ⊆ neighborsIn G S v \ W := by
    intro w j
    obtain ⟨n,a⟩ := mem_neighbors.mp j
    exact mem_sdiff.mpr ⟨n,fun b => disjoint_left.mp (avoid w b) i
      (mem_neighbors.mpr ⟨sub i,a.symm⟩)⟩
  have b := h.substitute m sub ind keep
  rw [card_sdiff_of_subset u] at b
  have := card_le_card u
  omega

def Encoded (G : SimpleGraph V) (S : Finset V) (v : V)
    (g : List ℕ) (f : ℕ → V) (bits : V → ℕ) : Prop :=
  ∀ w ∈ neighborsIn G S v, Codes f g.length (bits w) (neighborsIn G (dual G S v) w)

/-- For exclusion arguments the recorded set can be larger than the
true row. A numbering of a surviving extension still requires equality. -/
def CoversRows (G : SimpleGraph V) (S : Finset V) (v : V)
    (g : List ℕ) (f : ℕ → V) (bits : V → ℕ) : Prop :=
  ∀ w ∈ neighborsIn G S v, ∃ J, neighborsIn G (dual G S v) w ⊆ J ∧
    Codes f g.length (bits w) J

theorem disjoint_hits (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) {bits : V → ℕ} (enc : CoversRows G S v g f bits)
    (x) (i : x ∈ neighborsIn G S v) (y) (j : y ∈ neighborsIn G S v) (ne : x ≠ y) :
    signatureAt k (bits x) (largest g k) &&& signatureAt k (bits y) (largest g k) = 0 := by
  by_contra nz
  obtain ⟨a,p⟩ := Nat.exists_testBit_of_ne_zero nz
  rw [Nat.testBit_and,Bool.and_eq_true] at p
  obtain ⟨z,l,size,ax,ay⟩ := common_bit_at p.1 p.2
  unfold largest at l
  obtain ⟨T,sub,ind,card,c⟩ := r.all_sound (List.mem_filter.mp l).1
  have bound := missed h m sub ind (W := {x,y})
    (insert_subset i (singleton_subset_iff.mpr j)) (by
      intro w u
      rcases mem_insert.mp u with eq|eq
      · rw [eq]
        obtain ⟨_,u,b⟩ := enc x i
        exact Disjoint.mono_right u (r.disjoint sub c b ax)
      rw [mem_singleton.mp eq]
      obtain ⟨_,u,b⟩ := enc y j
      exact Disjoint.mono_right u (r.disjoint sub c b ay))
  rw [card_pair_eq_two_iff.mpr ne,card,size] at bound
  omega

theorem respects_rows (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) {bits : V → ℕ} (enc : CoversRows G S v g f bits)
    {ws : List V} (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v) :
    respects g k (ws.map bits) = true := by
  unfold respects passes
  apply List.all_eq_true.mpr
  intro z l
  obtain ⟨T,sub,ind,card,c⟩ := r.all_sound l
  let ys := ws.filter fun w => z.1 &&& bits w == 0
  have info (w) (i : w ∈ ys.toFinset) : w ∈ neighborsIn G S v ∧ z.1 &&& bits w = 0 := by
    obtain ⟨u,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp i)
    exact ⟨by rw [← allW]; exact List.mem_toFinset.mpr u,by simpa using e⟩
  have b := missed h m sub ind (W := ys.toFinset) (fun _ i => (info _ i).1)
    (by
      intro w i
      obtain ⟨_,u,b⟩ := enc w (info w i).1
      exact Disjoint.mono_right u (r.disjoint sub c b (info w i).2))
  rw [card,List.toFinset_card_of_nodup (show ys.Nodup from nd.filter _)] at b
  rw [decide_eq_true_eq,List.filter_map,List.length_map]
  exact b

/-- The budget counts edges from the open neighborhood into the cut.
The output orders those neighbors, without identifying equal rows. -/
theorem complete (h : Thin G S (k+1)) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (num : (neighborsIn G S v).card = d)
    (budget : mass G S = mass G (dual G S v) + 2*(d+t)) :
    ∃ (ws : List V) (bits : V → ℕ), ws.Nodup ∧ ws.toFinset = neighborsIn G S v ∧
      Encoded G S v g f bits ∧ ws.map bits ∈ completions g k d t := by
  have one (w) (i : w ∈ neighborsIn G S v) :=
    r.all_complete (J := neighborsIn G (dual G S v) w) (filter_subset _ _)
      ((neighbors_independent h.tf (mem_neighbors.mp i).1).subset
        (filter_subset_filter _ sdiff_subset))
  choose! z mem code size using one
  let p := fun w => pick g k (z w)
  let bits := fun w => (p w).bits
  have enc : Encoded G S v g f bits := code
  have cover : CoversRows G S v g f bits := fun w i => ⟨_,Subset.rfl,enc w i⟩
  have cost (w) (i : w ∈ neighborsIn G S v) : (p w).size + 1 = (neighborsIn G S w).card := by
    change (z w).2 + 1 = _
    rw [← size w i]
    exact h.row_size m i
  have sum : (∑ w ∈ neighborsIn G S v, (p w).size) = t := by
    have eq := sum_congr rfl cost
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,num,← rowsum] at eq
    have := h.mass_split m
    omega
  have bound (w) (i : w ∈ neighborsIn G S v) : (p w).size ≤ k := by
    have := cost w i
    have := h.deg (mem_neighbors.mp i).1
    omega
  obtain ⟨ws,nd,allW,ok⟩ := chooseRows_complete p num sum
    (pool := (allRows g).map (pick g k)) (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    bound (disjoint_hits h m r cover)
  exact ⟨ws,bits,nd,allW,enc,List.mem_filter.mpr ⟨ok,respects_rows h m r cover nd allW⟩⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch
