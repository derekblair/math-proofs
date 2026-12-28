import HasseGuidedStream

/-! Expose both configurations of every instruction of the word-driven
reader. The theorem applies to arbitrary accepted packets and arbitrary
initial files. It does not assume that a producer chose their boundaries. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L A : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {s : State K L Tally}

/-- Single-step specification. As in supply, a wrong word or an
instruction after halt rejects. The callback receives the packed shot. -/
def watchSupply (P : Program K L) (see : A → Shot K L → A) :
    List ℕ → State K L Tally → A → Option (State K L Tally × A)
  | [], r, a => some (r,a)
  | _ :: _, ⟨none,_,_⟩, _ => none
  | z :: zs, ⟨some l,v,h⟩, a =>
    match reissue P l v z with
    | none => none
    | some x => watchSupply P see zs (x.commit h) (see a x)

theorem watchSupply_forget (P : Program K L) (see : A → Shot K L → A)
    (zs : List ℕ) (s : State K L Tally) (a : A) :
    (watchSupply P see zs s a).map Prod.fst = supply P zs s := by
  induction zs generalizing s a with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨pc,v,h⟩ := s
    cases pc with
    | none => rfl
    | some l =>
      rw [watchSupply,supply]
      cases reissue P l v z with
      | none => rfl
      | some x => exact ih (x.commit h) (see a x)

private theorem watch_linked {d : Config K L}
    (links : Linked P (cfg s.pc (memory s.stacks 0)) es d)
    (see : A → Shot K L → A) (f : A → Edge K L → A)
    (agree : ∀ b l v, see b (expose P l v) = f b (expose P l v).edge) (a : A) :
    ∃ u, watchSupply P see (es.map (edgeStamp P)) s a = some (u,es.foldl f a) ∧
      cfg u.pc (memory u.stacks 0) = d := by
  induction es generalizing s a with
  | nil => exact ⟨s,rfl,links⟩
  | cons e es ih =>
    obtain ⟨pc,v,h⟩ := s
    cases pc with
    | none =>
      have bad := links.2.1
      cases bad
    | some l =>
      let x := expose P l v
      have same : e = x.edge :=
        Prod.ext links.1 (Option.some.inj (links.2.1.symm.trans (expose_step P l v).1))
      subst e
      obtain ⟨u,pass,dst⟩ := ih (s := x.commit h) (a := see a x) links.2.2
      have code : edgeStamp P x.edge = x.code := (expose_step P l v).2.2
      have step : see a x = f a x.edge := agree a l v
      rw [step] at pass
      refine ⟨u,?_,dst⟩
      rw [List.map_cons,code,List.foldl_cons,watchSupply,reissue_eq,if_pos rfl]
      exact pass

/-- One and the same edge list works for *all* callbacks. An observer
may read all private stacks, compare successive configurations or
record the entire ordered list, including a final edge to halt. -/
theorem packets_watch {eq : MatchPC L} {xs : List Packet} {u : State K L Tally}
    (ok : xs.foldl (acceptPacket P eq) (some s) = some u) :
    ∃ edges : List (Edge K L),
      Linked P (cfg s.pc (memory s.stacks 0)) edges (cfg u.pc (memory u.stacks 0)) ∧
      edges.map (edgeStamp P) = xs.flatMap Packet.words ∧
      ∀ (B : Type) (see : B → Shot K L → B) (f : B → Edge K L → B),
        (∀ b l v, see b (expose P l v) = f b (expose P l v).edge) →
        ∀ a, ∃ r, watchSupply P see (xs.flatMap Packet.words) s a = some (r,edges.foldl f a) ∧
          supply P (xs.flatMap Packet.words) s = some r ∧
          cfg r.pc (memory r.stacks 0) = cfg u.pc (memory u.stacks 0) := by
  obtain ⟨_,p,start,⟨edges,links,words⟩,_⟩ := packets_ok ok
  have sp := Option.some.inj start
  subst p
  refine ⟨edges,links,words,?_⟩
  intro B see f agree a
  obtain ⟨r,pass,last⟩ := watch_linked (s := s) links see f agree a
  rw [words] at pass
  refine ⟨r,pass,?_,last⟩
  rw [← watchSupply_forget P see _ s a,pass] <;> rfl

end HasseCounting.Stack.Replay.Batch
