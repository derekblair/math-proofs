import Std
namespace TokushigeFiveBlocks
abbrev Roster := Nat → Option (List Nat)
def Covers (edges : Roster) (sel avail : List Nat) (k : Nat) : Prop :=
  ∀ p : List Nat, p.Nodup → p ⊆ avail → p.length=k →
    ∃ i b, edges i=some b ∧ b ⊆ p++sel

def apart (a b : List Nat) : Prop := ∀ x∈a, x∉b

theorem omission_list (rs : List (List Nat)) (p : List Nat)
    (hd : rs.Pairwise apart) (hm : ∀ r∈rs, ∃ x∈r, x∉p) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length=rs.length ∧
      ∀ x∈xs, x∉p ∧ ∃ r∈rs, x∈r := by
  induction rs with
  | nil => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hd
    obtain ⟨x,hxr,hxp⟩ := hm r (by simp)
    obtain ⟨xs,hn,hl,hw⟩ := ih htail (fun t ht => hm t (by simp [ht]))
    have hx : x ∉ xs := by
      intro h
      obtain ⟨_,t,ht,hxt⟩ := hw x h
      exact hhead t ht x hxr hxt
    refine ⟨x::xs, List.nodup_cons.mpr ⟨hx,hn⟩, by simp [hl],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hxp,r,by simp,hxr⟩
    · obtain ⟨hzp,t,ht,hzt⟩ := hw z hz
      exact ⟨hzp,t,by simp [ht],hzt⟩

theorem cover_dead (edges : Roster) (sel avail : List Nat) (k : Nat)
    (h : avail.length<k) : Covers edges sel avail k := by
  intro p hp hs hk
  have := hp.length_le_of_subset hs
  omega

theorem cover_pack (edges : Roster) (sel avail : List Nat) (k : Nat)
    (rs : List (List Nat)) (hd : rs.Pairwise apart)
    (hv : ∀ r∈rs, r ⊆ avail)
    (he : ∀ r∈rs, ∃ i b, edges i=some b ∧ b ⊆ r++sel)
    (hcap : avail.length-rs.length < k) : Covers edges sel avail k := by
  intro p hp hpa hpk
  by_cases hgood : ∃ r∈rs, r ⊆ p
  · obtain ⟨r,hr,hri⟩ := hgood
    obtain ⟨i,b,hi,hb⟩ := he r hr
    refine ⟨i,b,hi,?_⟩
    intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp (hb hx)).imp (fun hr => hri hr) id)
  · have hm : ∀ r∈rs, ∃ x∈r, x∉p := by
      intro r hr
      apply Classical.byContradiction
      intro hn
      apply hgood
      refine ⟨r,hr,?_⟩
      intro x hx
      by_cases hxp : x∈p
      · exact hxp
      · exact False.elim (hn ⟨x,hx,hxp⟩)
    obtain ⟨xs,hxs,hxl,hs⟩ := omission_list rs p hd hm
    have hn : (xs++p).Nodup :=
      List.nodup_append.mpr ⟨hxs,hp,fun x hx y hy hxy => (hs x hx).1 (hxy ▸ hy)⟩
    have hall : xs++p ⊆ avail := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨_,r,hr,hxr⟩ := hs x hx
        exact hv r hr hxr
      · exact hpa hx
    have hle := hn.length_le_of_subset hall
    simp only [List.length_append,hxl,hpk] at hle
    omega

theorem cover_force (edges : Roster) (sel avail : List Nat) (k x i : Nat) (b : List Nat)
    (hx : x∈avail) (he : edges i=some b) (hb : b ⊆ x::sel)
    (hnext : Covers edges sel (avail.erase x) k) : Covers edges sel avail k := by
  intro p hn hpa hl
  by_cases h : x∈p
  · refine ⟨i,b,he,?_⟩
    intro y hy
    rcases List.mem_cons.mp (hb hy) with rfl|hy
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr hy)
  · apply hnext p hn _ hl
    intro y hy
    have hne : y≠x := by intro e; subst y; exact h hy
    exact (List.mem_erase_of_ne hne).mpr (hpa hy)

theorem cover_fork (edges : Roster) (sel avail : List Nat) (k x : Nat)
    (hinc : Covers edges (x::sel) (avail.erase x) k)
    (hex : Covers edges sel (avail.erase x) (k+1)) :
    Covers edges sel avail (k+1) := by
  intro p hn hpa hl
  by_cases h : x∈p
  · have hsub : p.erase x ⊆ avail.erase x := by
      intro y hy
      have hne : y≠x := by
        intro e
        subst y
        exact hn.not_mem_erase hy
      exact (List.mem_erase_of_ne hne).mpr (hpa (List.erase_subset hy))
    have hlen : (p.erase x).length=k := by rw [List.length_erase_of_mem h,hl]; omega
    obtain ⟨i,b,he,hb⟩ := hinc (p.erase x) (hn.erase x) hsub hlen
    refine ⟨i,b,he,?_⟩
    intro y hy
    rcases List.mem_append.mp (hb hy) with hy|hy
    · exact List.mem_append.mpr (Or.inl (List.erase_subset hy))
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr hy)
  · apply hex p hn _ hl
    intro y hy
    have hne : y≠x := by intro e; subst y; exact h hy
    exact (List.mem_erase_of_ne hne).mpr (hpa hy)

#print axioms cover_pack
#print axioms cover_force
#print axioms cover_fork
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks

def restOf (sel b : List Nat) : List Nat := b.filter (fun x => !sel.contains x)

theorem restOf_covers (sel b : List Nat) : b ⊆ restOf sel b ++ sel := by
  intro x hx
  by_cases h : x ∈ sel
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl (by simp [restOf,hx,h]))

def forceRead (edges : Roster) (sel : List Nat) :
    Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0,avail,ts => some (avail,ts)
  | n+1,avail,i::ts => do
    let b ← edges i
    match restOf sel b with
    | [x] => if avail.contains x then forceRead edges sel n (avail.erase x) ts else none
    | _ => none
  | _,_,_ => none

theorem forceRead_sound (edges : Roster) (sel : List Nat) (n k : Nat)
    (avail ts avail' ts' : List Nat)
    (h : forceRead edges sel n avail ts = some (avail',ts'))
    (hnext : Covers edges sel avail' k) : Covers edges sel avail k := by
  induction n generalizing avail ts with
  | zero =>
    have hs : avail=avail' := (Prod.mk.inj (Option.some.inj h)).1
    rwa [hs]
  | succ n ih =>
    cases ts with
    | nil => simp [forceRead] at h
    | cons i ts =>
      cases he : edges i with
      | none => simp [forceRead,he] at h
      | some b =>
        cases hr : restOf sel b with
        | nil => simp [forceRead,he,hr] at h
        | cons x rest =>
          cases rest with
          | cons y rest => simp [forceRead,he,hr] at h
          | nil =>
            by_cases hx : x∈avail
            · apply cover_force edges sel avail k x i b hx he
              · simpa only [hr,List.singleton_append] using restOf_covers sel b
              · apply ih (avail.erase x) ts
                simpa [forceRead,he,hr,List.contains_iff_mem,hx] using h
            · simp [forceRead,he,hr,hx] at h

def packRead (edges : Roster) (sel avail : List Nat) :
    Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,ts => some ([],ts)
  | n+1,i::ts => do
    let b ← edges i
    let r := restOf sel b
    if !r.isEmpty && r.all (fun x => avail.contains x) then
      let (rs,ts') ← packRead edges sel avail n ts
      if rs.all (fun t => r.all (fun x => !t.contains x)) then some (r::rs,ts') else none
    else none
  | _,_ => none

theorem packRead_sound (edges : Roster) (sel avail : List Nat) (n : Nat)
    (ts ts' : List Nat) (rs : List (List Nat))
    (h : packRead edges sel avail n ts = some (rs,ts')) :
    rs.length=n ∧ rs.Pairwise apart ∧ (∀ r∈rs, r ⊆ avail) ∧
      (∀ r∈rs, ∃ i b, edges i=some b ∧ b ⊆ r++sel) := by
  induction n generalizing ts ts' rs with
  | zero =>
    have hs : []=rs := (Prod.mk.inj (Option.some.inj h)).1
    subst rs
    simp
  | succ n ih =>
    cases ts with
    | nil => simp [packRead] at h
    | cons i ts =>
      cases he : edges i with
      | none => simp [packRead,he] at h
      | some b =>
        let r := restOf sel b
        have hb : b ⊆ r++sel := restOf_covers sel b
        simp only [packRead,he] at h
        change (if !r.isEmpty && r.all (fun x => avail.contains x) then
          (packRead edges sel avail n ts).bind (fun p =>
            if p.1.all (fun t => r.all (fun x => !t.contains x)) then some (r::p.1,p.2) else none)
          else none)=some (rs,ts') at h
        split at h
        next hcheck =>
          cases hp : packRead edges sel avail n ts with
          | none => simp [hp] at h
          | some z =>
            rcases z with ⟨zs,ts0⟩
            simp only [hp,Option.bind_some] at h
            split at h
            next hd =>
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
              obtain ⟨hl,hp,hs,hw⟩ := ih _ _ _ ‹packRead edges sel avail n ts = some (zs, ts0)›
              refine ⟨by simp [hl], List.pairwise_cons.mpr ⟨?_,hp⟩,?_,?_⟩
              · intro t ht x hx
                have hh := List.all_eq_true.mp (List.all_eq_true.mp hd t ht) x hx
                simpa using hh
              · intro y hy x hx
                rcases List.mem_cons.mp hy with rfl|hy
                · simp only [Bool.and_eq_true] at hcheck
                  have hh := hcheck.2
                  exact List.contains_iff_mem.mp (List.all_eq_true.mp hh x hx)
                · exact hs y hy hx
              · intro y hy
                rcases List.mem_cons.mp hy with rfl|hy
                · exact ⟨i,b,he,hb⟩
                · exact hw y hy
            next _ => contradiction
        next _ => contradiction

def dpllCheck (edges : Roster) : Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_,_ => none
  | f+1,sel,avail,k,n::ts => do
    let (avail,ts) ← forceRead edges sel n avail ts
    match ts with
    | 0::zs => if avail.length<k then some zs else none
    | 1::m::zs => do
      let (_,zs') ← packRead edges sel avail m zs
      if avail.length-m<k then some zs' else none
    | 2::x::zs =>
      if avail.contains x && decide (k>0) then
        (do
          let zs' ← dpllCheck edges f (x::sel) (avail.erase x) (k-1) zs
          dpllCheck edges f sel (avail.erase x) k zs')
      else none
    | _ => none
  | _,_,_,_,_ => none

#print axioms forceRead_sound
#print axioms packRead_sound
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks

theorem dpllCheck_sound (edges : Roster) (fuel : Nat) (sel avail : List Nat) (k : Nat)
    (ts out : List Nat) (h : dpllCheck edges fuel sel avail k ts = some out) :
    Covers edges sel avail k := by
  induction fuel generalizing sel avail k ts out with
  | zero => simp [dpllCheck] at h
  | succ f ih =>
    cases ts with
    | nil => simp [dpllCheck] at h
    | cons n ts =>
      cases hf : forceRead edges sel n avail ts with
      | none => simp [dpllCheck,hf] at h
      | some pair =>
        obtain ⟨v,t⟩ := pair
        apply forceRead_sound edges sel n k avail ts v t hf
        cases t with
        | nil => simp [dpllCheck,hf] at h
        | cons a t =>
          cases a with
          | zero =>
            simp only [dpllCheck,hf] at h
            change (if v.length<k then some t else none)=some out at h
            split at h
            next hc => exact cover_dead edges sel v k hc
            next _ => contradiction
          | succ a =>
            cases a with
            | zero =>
              cases t with
              | nil => simp [dpllCheck,hf] at h
              | cons m t =>
                cases hp : packRead edges sel v m t with
                | none => simp [dpllCheck,hf,hp] at h
                | some pair =>
                  obtain ⟨rs,t'⟩ := pair
                  simp only [dpllCheck,hf] at h
                  change (do
                    let z ← packRead edges sel v m t
                    if v.length-m<k then some z.2 else none)=some out at h
                  rw [hp] at h
                  change (if v.length-m<k then some t' else none)=some out at h
                  split at h
                  next hc =>
                    obtain ⟨hl,hd,hv,he⟩ := packRead_sound edges sel v m t t' rs hp
                    exact cover_pack edges sel v k rs hd hv he (by rwa [hl])
                  next _ => contradiction
            | succ a =>
              cases a with
              | zero =>
                cases t with
                | nil => simp [dpllCheck,hf] at h
                | cons x t =>
                  cases k with
                  | zero => simp [dpllCheck,hf] at h
                  | succ k =>
                    simp only [dpllCheck,hf] at h
                    change (if v.contains x && decide (k+1>0) then
                      ((dpllCheck edges f (x::sel) (v.erase x) k t).bind
                        (fun zs => dpllCheck edges f sel (v.erase x) (k+1) zs))
                      else none)=some out at h
                    split at h
                    next _ =>
                      cases hi : dpllCheck edges f (x::sel) (v.erase x) k t with
                      | none => simp [hi] at h
                      | some t' =>
                        have he : dpllCheck edges f sel (v.erase x) (k+1) t' = some out := by
                          simpa [hi] using h
                        exact cover_fork edges sel v k x (ih _ _ _ _ _ hi) (ih _ _ _ _ _ he)
                    next _ => contradiction
              | succ a => simp [dpllCheck,hf] at h

theorem covers_remap (A B : Roster) (translation : Nat → Nat)
    (h : ∀ i e, A i=some e → B (translation i)=some e)
    (sel avail : List Nat) (k : Nat) (hc : Covers A sel avail k) :
    Covers B sel avail k := by
  intro p hp hsub hk
  obtain ⟨i,e,he,hh⟩ := hc p hp hsub hk
  exact ⟨translation i,e,h i e he,hh⟩

#print axioms dpllCheck_sound
end TokushigeFiveBlocks
