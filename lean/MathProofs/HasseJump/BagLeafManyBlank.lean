import MathProofs.HasseJump.BagLeafManyAttach
import MathProofs.HasseJump.BagLeafWeaveRead

/-! # An absent common successor can still have private branches

Every input contributes an empty padding realization. Its root and
its intersection with the local area are empty, but it need not have
an empty name set. Attach all the supplied trees at the empty root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

variable {m n k : ℕ} {c : Site m n} {g : Fin m → GuideTree n}

def blank : Label m n := ⟨∅,∅,fun _ => none,.tip ∅ 0⟩

theorem blank_valid (c : Site m n) (k : ℕ) : Valid c k blank := by
  refine ⟨subset_rfl,empty_subset _,fun _ => subset_rfl,fun _ => subset_rfl,?_⟩
  simp [blank,load]

def hung (g : Fin m → GuideTree n) : List (Fin m) → GuideTree n
  | [] => .tip ∅
  | i :: is => .fork ∅ (hung g is) (g i)

theorem hung_root (g : Fin m → GuideTree n) (is : List (Fin m)) :
    (hung g is).bag = ∅ := by cases is <;> rfl

theorem hung_names (g : Fin m → GuideTree n) (is : List (Fin m)) :
    (hung g is).names = is.toFinset.biUnion (namesOf g) := by
  induction is with
  | nil => simp [hung,GuideTree.names]
  | cons i is ih =>
    rw [hung,GuideTree.names,ih,List.toFinset_cons,biUnion_insert,empty_union,union_comm]
    rfl

theorem hung_keep (g : Fin m → GuideTree n) {is : List (Fin m)} {i : Fin m}
    (h : i ∈ is) : Keeps (g i) (hung g is) := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [hung]
    rcases List.mem_cons.mp h with rfl | r
    · exact fun _ m => ⟨_,mem_insert_of_mem (mem_union_right _ m),subset_rfl⟩
    exact (ih r).trans (fun _ m => ⟨_,mem_insert_of_mem (mem_union_left _ m),subset_rfl⟩)

theorem hung_ok (f : inputs c.side c.adh k (fun _ => none) g)
    (is : List (Fin m)) (nd : is.Nodup) :
    (hung g is).Linked ∧ Realizes c.total c.out k (.tip ∅ 0) (hung g is) := by
  induction is with
  | nil => exact ⟨trivial,pad⟩
  | cons i is ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ll,p⟩ := ih tail
    have out : (g i).names ∩ c.area ⊆ ∅ :=
      (subset_inter inter_subset_left
        (subset_inter (inter_subset_left.trans (f i).2.2) inter_subset_right)).trans
          (nil_feed (f i)).2.le
    have sep : (hung g is).names ∩ (g i).names ⊆ ∅ := by
      rw [hung_names]
      intro x hx
      obtain ⟨q,r⟩ := mem_inter.mp hx
      obtain ⟨j,w,u⟩ := mem_biUnion.mp q
      have ne : j ≠ i := fun eq => off (eq ▸ List.mem_toFinset.mp w)
      exact out (mem_inter.mpr ⟨r,c.apart j i ne (mem_inter.mpr ⟨(f j).2.2 u,(f i).2.2 r⟩)⟩)
    have ok := p.hide (small (f i).1)
      (by rw [hung_root]; exact (inter_subset_inter subset_rfl c.sub).trans out)
    rw [hung_root] at ok
    rw [hung]
    exact ⟨⟨ll,(f i).2.1,by simp,by simp,sep⟩,ok⟩

def empty (f : inputs c.side c.adh k (fun _ => none) g) :
    Merged c k blank (.tip ∅ 0) (.tip ∅) g := by
  obtain ⟨link,p⟩ := hung_ok f _ (List.nodup_finRange m)
  have root : rootsOf g = fun _ => ∅ := funext fun i => (nil_feed (f i)).1
  refine ⟨_,?_,?_,link,p,?_,fun i => hung_keep g (by simp)⟩
  · ext x
    simp [hung_root,Label.root,root,blank,mem_region]
  · have all : (List.finRange m).toFinset = univ := by ext; simp
    rw [hung_names,all,Label.names,region]
    exact (empty_union _).symm
  intro W e
  have base : W = ∅ := mem_singleton.mp e
  let z := hung g (List.finRange m)
  exact ⟨z.bag,by change z.bag ∈ z.bags; cases z <;> simp [GuideTree.bag,GuideTree.bags],by rw [base]; exact empty_subset _⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
