import MathProofs.PolyspacePoset.ReadFields

/-! The one-bit readers agree with all four field layouts, even
on truncated strings. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n : ℕ}

def halfCursor (p : Machine.Matrix n) : BitCursor (Half p) :=
  tagCursor >>= fun tag =>
    match tag with
    | some false =>
      natCursor >>= fun j =>
      domainCursor p >>= fun r =>
      pure (.left j r)
    | some true =>
      natCursor >>= fun j =>
      pointCursor p >>= fun x =>
      natCursor >>= fun i =>
      pure (.right j x i)
    | _ => pure (.left 0 [])

theorem cursor_half (p : Machine.Matrix n) (t : Strip) :
    (halfCursor p).read t = takeHalf p t := by
  rcases t with _|⟨(_|_),t⟩ <;>
    simp only [halfCursor,BitCursor.read_bind,BitCursor.read_stop,takeHalf,
      cursor_tag,cursor_nil,
      cursor_nat,cursor_domain,cursor_point]

def kindCursor (p : Machine.Matrix n) : BitCursor (ScanKind p) :=
  tagCursor >>= fun tag =>
    match tag with
    | some false =>
      natCursor >>= fun j =>
      pure (.outer j)
    | some true =>
      flagCursor >>= fun v =>
      natCursor >>= fun k =>
      domainCursor p >>= fun q =>
      domainCursor p >>= fun o =>
      pure (.inner v k q o)
    | _ => pure (.outer 0)

theorem cursor_kind (p : Machine.Matrix n) (t : Strip) :
    (kindCursor p).read t = takeKind p t := by
  rcases t with _|⟨(_|_),t⟩ <;>
    simp only [kindCursor,BitCursor.read_bind,BitCursor.read_stop,takeKind,
      cursor_tag,cursor_nil,
      cursor_nat,cursor_flag,cursor_domain]

def filterCursor (p : Machine.Matrix n) : BitCursor (Filter p) :=
  pairCursor >>= fun tag =>
    match tag with
    | (some false,some false) =>
      flagCursor >>= fun v =>
      domainCursor p >>= fun q =>
      domainCursor p >>= fun o =>
      pure (.single v q o)
    | (some false,some true) =>
      flagCursor >>= fun v =>
      natCursor >>= fun k =>
      domainCursor p >>= fun q =>
      domainCursor p >>= fun o =>
      domainCursor p >>= fun l =>
      pure (.fork v k q o l)
    | (some true,some false) =>
      halfCursor p >>= fun h =>
      domainCursor p >>= fun l =>
      pure (.last h l)
    | _ => pure (.single false [] [])

theorem cursor_filter (p : Machine.Matrix n) (t : Strip) :
    (filterCursor p).read t = takeFilter p t := by
  rcases t with _|⟨(_|_),_|⟨(_|_),t⟩⟩ <;>
    simp only [filterCursor,BitCursor.read_bind,BitCursor.read_stop,takeFilter,
      cursor_empty,cursor_short,cursor_pair,
      cursor_flag,cursor_domain,cursor_nat,cursor_half]

def taskCursor (p : Machine.Matrix n) : BitCursor (Request p) :=
  pairCursor >>= fun tag =>
    match tag with
    | (some false,some false) =>
      flagCursor >>= fun v =>
      natCursor >>= fun k =>
      domainCursor p >>= fun q =>
      domainCursor p >>= fun o =>
      natCursor >>= fun a =>
      pure (.core v k q o a)
    | (some false,some true) =>
      halfCursor p >>= fun h =>
      domainCursor p >>= fun l =>
      natCursor >>= fun a =>
      pure (.terminal h l a)
    | (some true,some false) =>
      kindCursor p >>= fun c =>
      domainCursor p >>= fun u =>
      domainCursor p >>= fun l =>
      natCursor >>= fun a =>
      pure (.scan c u l a)
    | (some true,some true) =>
      filterCursor p >>= fun f =>
      domainCursor p >>= fun u =>
      domainCursor p >>= fun l =>
      natCursor >>= fun a =>
      pure (.pick f u l a)
    | _ => pure (.core false 0 [] [] 0)

theorem cursor_task (p : Machine.Matrix n) (t : Strip) :
    (taskCursor p).read t = takeTask p t := by
  rcases t with _|⟨(_|_),_|⟨(_|_),t⟩⟩ <;>
    simp only [taskCursor,BitCursor.read_bind,BitCursor.read_stop,takeTask,
      cursor_empty,cursor_short,cursor_pair,
      cursor_flag,cursor_nat,cursor_domain,cursor_half,cursor_kind,cursor_filter]

end PolyspacePoset.Store
