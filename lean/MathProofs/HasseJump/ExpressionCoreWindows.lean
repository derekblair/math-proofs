import MathProofs.HasseJump.ExpressionCoreScreen
import MathProofs.HasseJump.ExpressionProbeBatchTime

/-! # Many orders from a list of uncertain prefixes

Store a definite prefix and every subset of a short following window.
Take differences of two stored prefixes to obtain the support list.
Neither permutations of a window nor simultaneous choices at all
boundaries are enumerated.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax Frontier
open Exterior (Listed Guided AdmitsOn)
open Cuts.Numeric (Masks)
open Probe.Numeric (masks)

def affordable (b h : ℕ) := decide (1 ≤ Exact.District.shrink b 2 h)

theorem affordable_iff (b h : ℕ) : affordable b h = true ↔ 2^h ≤ b := by
  rw [affordable,decide_eq_true_eq,Exact.District.shrink_eq,
    Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2)),one_mul]

def fringe (b : ℕ) (xs : List ℕ) (ij : ℕ × ℕ) :=
  bif affordable b ij.2 then (xs.drop ij.1).take ij.2 else []

def candidates (b : ℕ) (xs : List ℕ) (ij : ℕ × ℕ) :=
  (masks (fringe b xs ij)).map fun w => xs.take ij.1 ++ w

def prefixes (b : ℕ) (xs : List ℕ) : Masks :=
  let ends := List.range (xs.length+1)
  (ends ×ˢ ends).flatMap (candidates b xs)

def windows (n b : ℕ) (xs : List ℕ) : Masks :=
  let F := prefixes b xs
  (F ×ˢ F).map fun lr => listing (List.range n) (lr.2.toFinset \ lr.1.toFinset)

/-- A prefix may choose its own window, independently of all others. -/
def Framed (b : ℕ) (xs : List ℕ) (s : Finset ℕ) :=
  ∃ i ≤ xs.length, ∃ h ≤ xs.length, 2^h ≤ b ∧
    (xs.take i).toFinset ⊆ s ∧ s ⊆ (xs.take (i+h)).toFinset

def Near (b : ℕ) (xs ys : List ℕ) :=
  ∀ l r : List ℕ, ys = l ++ r → Framed b xs l.toFinset

private theorem subset_mask (xs : List ℕ) (s : Finset ℕ) :
    listing xs s ∈ masks xs := by
  induction xs using List.reverseRecOn with
  | nil => exact List.mem_cons_self
  | append_singleton xs x ih =>
    have step : masks (xs ++ [x]) = Probe.Numeric.extend (masks xs) x := by
      rw [masks,List.foldl_append] <;> rfl
    rw [step,Probe.Numeric.extend,List.mem_append]
    by_cases m : x ∈ s
    · exact .inr (List.mem_map.mpr ⟨_,ih,by simp [listing,m]⟩)
    · exact .inl (by simpa [listing,m] using ih)

variable {b n k : ℕ} {xs ys : List ℕ}

theorem framed_mem {s : Finset ℕ} (h : Framed b xs s) :
    ∃ w ∈ prefixes b xs, w.toFinset = s := by
  obtain ⟨i,hi,j,hj,fee,lo,up⟩ := h
  let tail := (xs.drop i).take j
  have cut : fringe b xs (i,j) = tail := by
    change (bif affordable b j then tail else []) = tail
    rw [(affordable_iff _ _).mpr fee,Bool.cond_true]
  refine ⟨xs.take i ++ listing tail s,List.mem_flatMap.mpr
    ⟨(i,j),List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hi),
      List.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,?_⟩,?_⟩
  · rw [candidates,cut]
    exact List.mem_map.mpr ⟨_,subset_mask tail s,rfl⟩
  · rw [List.take_add] at up
    ext x
    simp only [List.mem_toFinset,List.mem_append,listing,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact fun h => h.elim (fun m => lo (List.mem_toFinset.mpr m)) And.right
    · intro m
      exact (List.mem_append.mp (List.mem_toFinset.mp (up m))).imp_right fun z => ⟨z,m⟩

theorem window_mem {l m r : List ℕ} (h : Near b xs (l ++ m ++ r))
    (nd : (l ++ m ++ r).Nodup) :
    listing (List.range n) m.toFinset ∈ windows n b xs := by
  obtain ⟨v,hv,a⟩ := framed_mem (h l (m ++ r) (List.append_assoc _ _ _))
  obtain ⟨w,hw,c⟩ := framed_mem (h (l ++ m) r rfl)
  have dis := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
  refine List.mem_map.mpr ⟨(v,w),List.mem_product.mpr ⟨hv,hw⟩,?_⟩
  change listing (List.range n) (w.toFinset \ v.toFinset) = _
  rw [a,c]
  apply congrArg (listing (List.range n))
  ext x
  simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_append]
  exact ⟨fun ⟨u,z⟩ => u.resolve_left z, fun u => ⟨.inr u,fun z => dis x z x u rfl⟩⟩

theorem guided (t : Term (Fin n) (Fin k)) (l r : List ℕ)
    (near : Near b xs (l ++ Coded.leaves (named t) ++ r))
    (nd : (l ++ Coded.leaves (named t) ++ r).Nodup) :
    Guided (Listed (windows n b xs)) t := by
  have root (u : Term (Fin n) (Fin k)) (a c : List ℕ)
      (h : Near b xs (a ++ Coded.leaves (named u) ++ c))
      (m : (a ++ Coded.leaves (named u) ++ c).Nodup) :
      Listed (windows n b xs) u.verts := by
    rw [Listed,← Exterior.leaf_set]
    exact window_mem h m
  induction t generalizing l r with
  | empty i => exact root (.empty i) l r near nd
  | leaf x i => exact root (.leaf x i) l r near nd
  | paint i j t ih =>
    have eq : Coded.leaves (named (.paint i j t)) = Coded.leaves (named t) := by
      simp [Coded.leaves,named,encode]
    rw [eq] at near nd
    exact ih l r near nd
  | link i j t ih =>
    have eq : Coded.leaves (named (.link i j t)) = Coded.leaves (named t) := by
      simp [Coded.leaves,named,encode]
    rw [eq] at near nd
    exact ih l r near nd
  | fork a c ia ic =>
    have eq : Coded.leaves (named (.fork a c)) =
        Coded.leaves (named a) ++ Coded.leaves (named c) := by
      simp [Coded.leaves,named,encode]
    refine ⟨root (.fork a c) l r near nd,ia l (Coded.leaves (named c) ++ r) ?_ ?_,
      ic (l ++ Coded.leaves (named a)) r ?_ ?_⟩ <;>
      simp only [eq,List.append_assoc] at near nd ⊢ <;> assumption

theorem window_admits {d : Bool} {p : Poset} {t : Term (Fin p.code.N) (Fin k)}
    (pres : t.Presents d (Profiles.target d p)) (near : Near b xs (Coded.leaves (named t))) :
    AdmitsOn d p (windows p.code.N b xs) k := by
  have nd := (Exterior.leaf_perm pres).nodup_iff.mpr List.nodup_range
  exact ⟨t,guided t [] [] (by simpa using near) (by simpa using nd),pres⟩

end HasseJump.Clique.Search.Cores
