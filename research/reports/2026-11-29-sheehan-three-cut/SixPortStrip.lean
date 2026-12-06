import Lean
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SixPortStrip
def aTriple : Nat → Nat × Nat × Nat
  | 0 => (0,1,1)
  | k+1 => let s := aTriple k; (s.2.1,s.2.2,s.2.2+s.1)
def aa (k : Nat) : Nat := (aTriple k).1
def uv : Nat → Nat × Nat
  | 0 => (1,2)
  | k+1 => let s := uv k; (1+s.2,1+s.1)
def uu (k : Nat) : Nat := (uv k).1
def vv (k : Nat) : Nat := (uv k).2

theorem a_rec (k : Nat) : aa (k+3)=aa (k+2)+aa k := rfl
theorem u_rec (k : Nat) : uu (k+1)=1+vv k := rfl
theorem v_rec (k : Nat) : vv (k+1)=1+uu k := rfl

def value (k : Nat) : Nat → Nat
  | 0 => 0
  | 1 => aa k
  | 2 => 1
  | 3 => aa (k+1)
  | 4 => aa (k+2)
  | 5 => aa (k+3)
  | 6 => uu k
  | 7 => vv k
  | 8 => aa (k+4)
  | _ => 0
def rules : List (List (List Nat)) := [[[],[0],[0,0]],[[3]],[[2],[0,2],[2,0]],[[4]],[[5],[1,4],[4,1]],[[3,5],[5,3],[8]],[[2,7],[7,2]],[[2,6],[6,2]],[[4,8],[8,4]]]
def classes : List Nat := [0,2,2,1,0,4,3,4,3,2,0,2,2,4,0,6,6,8,5,7,2,8,5,7,2,0,0,0,0,0,0,0,0,0,0,2,0,2,2,3,0,5,4,5,4,4,0,6,6,3,0,2,4,2,4,8,5,7,2,5,4,2,4,0,0,8,5,7,2,5,4,2,4,0,0]
def bases : List Nat := [0,1,1,0,0,1,1,1,1,1,0,1,1,1,0,1,1,2,1,2,1,2,1,2,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1,0,1,1,1,0,1,1,1,1,2,1,2,1,1,1,1,1,0,0,2,1,2,1,1,1,1,1,0,0]
def children : List (List (Fin 75)) := [[10],[11],[12],[49],[50],[59],[60],[69],[70],[25,35],[26,36],[27,37],[28,38],[13,3],[14,4],[61,57],[71,67],[17,5],[18,6],[51,47],[73,68],[21,7],[22,8],[53,48],[63,58],[],[],[],[],[],[],[],[],[],[],[25,35],[26,36],[27,37],[28,38],[45],[46],[55],[56],[65],[66],[13,3],[14,4],[61,57],[71,67],[45],[46],[1],[66],[2],[56],[17,5],[18,6],[51,47],[73,68],[55],[56],[1],[66],[0],[46],[21,7],[22,8],[53,48],[63,58],[65],[66],[2],[56],[0],[46]]
def cls (i : Fin 75) : Nat := classes[i.val]!
def child (i : Fin 75) : List (Fin 75) := children[i.val]!
def base (i : Fin 75) : Nat := bases[i.val]!
theorem base_cert (i : Fin 75) : base i=value 0 (cls i) := by
  exact (by decide : ∀ j : Fin 75, base j=value 0 (cls j)) i
theorem class_cert (i : Fin 75) : cls i<9 ∧ (child i).map cls ∈ rules[cls i]! := by
  exact (by decide : ∀ j : Fin 75, cls j<9 ∧ (child j).map cls ∈ rules[cls j]!) i

theorem rule_sound (k c : Nat) (L : List Nat) (hc : c<9)
    (h : L∈rules[c]!) : (L.map (value k)).sum = value (k+1) c := by
  have hcase : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨c=8 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [rules] at h
  all_goals
    first | subst L | rcases h with rfl|rfl|rfl
  all_goals simp [value,a_rec,u_rec,v_rec,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def transfer : Nat → Fin 75 → Nat
  | 0,i => base i
  | k+1,i => ((child i).map (transfer k)).sum

theorem transfer_exact (k : Nat) (i : Fin 75) : transfer k i=value k (cls i) := by
  induction k generalizing i with
  | zero => exact base_cert i
  | succ k ih =>
    simp only [transfer]
    have hh : (child i).map (transfer k) = (child i).map (fun j => value k (cls j)) := by
      apply List.map_congr_left
      intro j _
      exact ih j
    rw [hh]
    simpa [List.map_map, Function.comp_def] using rule_sound k (cls i) ((child i).map cls) (class_cert i).1 (class_cert i).2

theorem a_mono_step (k : Nat) : aa k ≤ aa (k+1) := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      change aa (k+2)≤aa (k+3)
      rw [a_rec]
      omega

theorem a_mono (i j : Nat) (h : i≤j) : aa i≤aa j := by
  induction j with
  | zero =>
    have z : i=0 := by omega
    rw [z]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · subst i; exact Nat.le_refl _
    · have hj : i≤j := by omega
      exact Nat.le_trans (ih hj) (a_mono_step j)

theorem a_pos (k : Nat) (h : 1≤k) : 1≤aa k := by
  have h' := a_mono 1 k h
  change aa 1 ≤ aa k at h'
  simpa [aa,aTriple] using h'

theorem a_two (k : Nat) (h : 4≤k) : 2≤aa k := by
  have h' := a_mono 4 k h
  simpa [aa,aTriple] using h'

theorem uv_pos (k : Nat) : 1≤uu k ∧ 1≤vv k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [u_rec,v_rec]
    omega

theorem only_constant_unique (k c : Nat) (hk : 4≤k) (hc : c<9)
    (h : value k c=1) : c=2 := by
  have hcase : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨c=8 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [value] at h
  · have hh:=a_two k hk; simp [value] at h; omega
  · rfl
  · have hh:=a_two (k+1) (by omega); simp [value] at h; omega
  · have hh:=a_two (k+2) (by omega); simp [value] at h; omega
  · have hh:=a_two (k+3) (by omega); simp [value] at h; omega
  · cases k with
    | zero=>omega
    | succ j=> have hp:=uv_pos j; simp [value,u_rec] at h; omega
  · cases k with
    | zero=>omega
    | succ j=> have hp:=uv_pos j; simp [value,v_rec] at h; omega
  · have hh:=a_two (k+4) (by omega); simp [value] at h; omega

#print axioms transfer_exact
#print axioms only_constant_unique

theorem v_ge_two (k : Nat) : 2≤vv k := by
  cases k with
  | zero => decide
  | succ k =>
    have hp := (uv_pos k).1
    rw [v_rec]
    omega

theorem u_ge_three (k : Nat) (hk : 1≤k) : 3≤uu k := by
  cases k with
  | zero => omega
  | succ k =>
    have hp := v_ge_two k
    rw [u_rec]
    omega

theorem base_four_le (k c : Nat) (hc : c<9) : value 0 c≤value k c := by
  have hcase : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨c=8 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [value]
  · exact a_mono 0 k (by omega)
  · simp [value]
  · exact a_mono 1 (k+1) (by omega)
  · exact a_mono 2 (k+2) (by omega)
  · exact a_mono 3 (k+3) (by omega)
  · exact (uv_pos k).1
  · exact v_ge_two k
  · exact a_mono 4 (k+4) (by omega)

theorem base_five_le (k c : Nat) (hk : 1≤k) (hc : c<9) : value 1 c≤value k c := by
  have hcase : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨c=8 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [value]
  · exact a_mono 1 k hk
  · simp [value]
  · exact a_mono 2 (k+1) (by omega)
  · exact a_mono 3 (k+2) (by omega)
  · exact a_mono 4 (k+3) (by omega)
  · exact u_ge_three k hk
  · exact v_ge_two k
  · exact a_mono 5 (k+4) (by omega)

theorem value_five_positive (c : Nat) (h : c<9) (hn : c≠0) : 0<value 1 c := by
  have hcase : c=1∨c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨c=8 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shrink_five (k : Nat) (i : Fin 75) (hk : 1≤k) (h : transfer k i=1) :
    transfer 1 i=1 := by
  rw [transfer_exact] at h ⊢
  have hc := (class_cert i).1
  have hh := base_five_le k (cls i) hk hc
  have hn : cls i≠0 := by
    intro hz
    rw [hz] at h
    simp [value] at h
  have hp := value_five_positive (cls i) hc hn
  omega

theorem shrink_four (k : Nat) (i : Fin 75) (hk : 4≤k) (h : transfer k i=1) :
    transfer 0 i=1 := by
  rw [transfer_exact] at h ⊢
  rw [only_constant_unique k (cls i) hk (class_cert i).1 h]
  rfl

theorem no_new_states_four (k : Nat) (i : Fin 75) : transfer 0 i≤transfer k i := by
  rw [transfer_exact,transfer_exact]
  exact base_four_le k (cls i) (class_cert i).1

theorem no_new_states_five (k : Nat) (i : Fin 75) (hk : 1≤k) : transfer 1 i≤transfer k i := by
  rw [transfer_exact,transfer_exact]
  exact base_five_le k (cls i) hk (class_cert i).1

#print axioms shrink_five
#print axioms shrink_four
#print axioms no_new_states_four
#print axioms no_new_states_five

theorem sole_five_exception (i : Fin 75) (h : transfer 1 i=1) (hz : transfer 0 i=0) :
    i=3 := by
  exact (by decide : ∀ j : Fin 75, transfer 1 j=1 → transfer 0 j=0 → j=3) i h hz
def singleSubstitutions : List (Fin 75) := [35,45,9,13,5,1,7,2]
def doubleSubstitutions : List (Fin 75) := [39,37,38,49,11,12,47,15,6,48,16,8]
theorem single_substitution_positive :
    singleSubstitutions.all (fun i => 0<transfer 1 i) = true := by decide
theorem double_substitution_positive :
    doubleSubstitutions.all (fun i => 0<transfer 1 i) = true := by decide

#print axioms sole_five_exception
#print axioms single_substitution_positive
#print axioms double_substitution_positive

def portStates : List (List (Nat×Nat)) := [[(4,5)],[(3,4)],[(3,5)],[(2,3)],[(2,3),(4,5)],[(2,4)],[(2,4),(3,5)],[(2,5)],[(2,5),(3,4)],[(1,2)],[(1,2),(4,5)],[(1,2),(3,4)],[(1,2),(3,5)],[(1,3)],[(1,3),(4,5)],[(1,3),(2,4)],[(1,3),(2,5)],[(1,4)],[(1,4),(3,5)],[(1,4),(2,3)],[(1,4),(2,5)],[(1,5)],[(1,5),(3,4)],[(1,5),(2,3)],[(1,5),(2,4)],[(0,1)],[(0,1),(4,5)],[(0,1),(3,4)],[(0,1),(3,5)],[(0,1),(2,3)],[(0,1),(2,3),(4,5)],[(0,1),(2,4)],[(0,1),(2,4),(3,5)],[(0,1),(2,5)],[(0,1),(2,5),(3,4)],[(0,2)],[(0,2),(4,5)],[(0,2),(3,4)],[(0,2),(3,5)],[(0,2),(1,3)],[(0,2),(1,3),(4,5)],[(0,2),(1,4)],[(0,2),(1,4),(3,5)],[(0,2),(1,5)],[(0,2),(1,5),(3,4)],[(0,3)],[(0,3),(4,5)],[(0,3),(2,4)],[(0,3),(2,5)],[(0,3),(1,2)],[(0,3),(1,2),(4,5)],[(0,3),(1,4)],[(0,3),(1,4),(2,5)],[(0,3),(1,5)],[(0,3),(1,5),(2,4)],[(0,4)],[(0,4),(3,5)],[(0,4),(2,3)],[(0,4),(2,5)],[(0,4),(1,2)],[(0,4),(1,2),(3,5)],[(0,4),(1,3)],[(0,4),(1,3),(2,5)],[(0,4),(1,5)],[(0,4),(1,5),(2,3)],[(0,5)],[(0,5),(3,4)],[(0,5),(2,3)],[(0,5),(2,4)],[(0,5),(1,2)],[(0,5),(1,2),(3,4)],[(0,5),(1,3)],[(0,5),(1,3),(2,4)],[(0,5),(1,4)],[(0,5),(1,4),(2,3)]]
def twoVertex (i : Fin 75) : Bool :=
  let L := portStates[i.val]!
  (L.length==1 || L.length==2) && L.all (fun (a,b) => a<3 && 3≤b)
def missing : List (Fin 75) := [63,73]
theorem two_vertex_exceptions (i : Fin 75) :
    twoVertex i = true → transfer 1 i=0 → i∈missing := by
  exact (by decide : ∀ j : Fin 75, twoVertex j=true → transfer 1 j=0 → j∈missing) i
theorem two_vertex_special_survives : twoVertex (3 : Fin 75)=true := by decide
theorem four_cells_odd (a b c d : Nat)
    (h0 : (a+d)%2=0) (h1 : (b+d)%2=0) (h2 : (c+d)%2=0)
    (ha : a%2=1) : b%2=1 ∧ c%2=1 ∧ d%2=1 := by omega

#print axioms two_vertex_exceptions
#print axioms two_vertex_special_survives
#print axioms four_cells_odd
end SixPortStrip
