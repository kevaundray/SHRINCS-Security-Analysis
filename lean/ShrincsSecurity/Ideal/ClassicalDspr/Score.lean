module

public import ShrincsSecurity.Ideal.ClassicalDspr.Unread

/-!
Run both stages before sampling the unread cells. The index and the
prediction may depend on the entire transcript. Only a negative prediction
can improve on the baseline, and it can do so only on a unique input.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal TweakableHash
open ShrincsSecurity ShrincsSecurity.Scheme ShrincsSecurity.Ideal
open ShrincsSecurity.Ideal.Games ShrincsSecurity.Complexity
open ShrincsSecurity.Notions.Generic HiddenSlice CollectionLemma
open SLHDSA (Adrs Bytes)

namespace ShrincsSecurity.Ideal.ClassicalDspr

open Finset
variable {T X Y : Type} [DecidableEq T] [DecidableEq X] [DecidableEq Y]

open scoped Classical

/-- Logical second-preimage event at a fixed row and message. -/
def another (emb : Y → X) (t : T) (m : Y) (f : T × X → Y) : Prop :=
  ∃ x, m ≠ x ∧ f (t,emb m) = f (t,emb x)

/-- true selects the prediction score. false selects the same-index baseline. -/
noncomputable def score (emb : Y → X) (pred : Bool) (Q : List (T × Y))
    (o : ℕ × Bool) (f : T × X → Y) : Bool :=
  match Q[o.1]? with
  | none => false
  | some (t,m) =>
    if pred then decide (another emb t m f ↔ o.2 = true) else decide (another emb t m f)

variable [Fintype Y] [Nonempty Y] [Fintype T] [Fintype X] [SampleableType (T × X → Y)]

omit [DecidableEq Y] in
/-- Conditional on all the answers already obtained, the event "no other
message" forces all remaining alternatives to miss one fixed value. -/
theorem missing {emb : Y → X} {t m q} {tbl : Tab T X Y}
    (h : Ready emb tbl t m q) :
    Pr{let f ← fillκ tbl}[¬ another emb t m f] ≤
      Pr{let f ← fillκ tbl}[another emb t m f] + advantageCap (Fintype.card Y) q := by
  obtain ⟨⟨y,hy⟩,S,hs,hu⟩ := h
  have hall : Pr{let f ← fillκ tbl}[¬ another emb t m f] ≤
      Pr{let g ← $ᵗ (T × X → Y)}[∀ d ∈ S, g d ≠ y] := by
    rw [fillκ,prEvent_map]
    refine prEvent_mono _ _ _ fun g hn d hd he => ?_
    obtain ⟨h₀,x,hx,rfl⟩ := hu d hd
    apply hn
    exact ⟨x,hx,by simp [Games.fill,h₀,hy,he]⟩
  rw [prEvent_not_eq_one_sub,avoid] at hall
  rw [prEvent_not_eq_one_sub]
  exact against_baseline _ (prEvent_le_one _) Fintype.card_pos hs hall

omit [DecidableEq Y] in
theorem score_le (emb : Y → X) (Q : List (T × Y)) (o : ℕ × Bool)
    (tbl : Tab T X Y) (q : ℕ)
    (h : ∀ t m, Q[o.1]? = some (t,m) → Ready emb tbl t m q) :
    Pr{let b ← score emb true Q o <$> fillκ tbl}[b = true] ≤
      Pr{let b ← score emb false Q o <$> fillκ tbl}[b = true] + advantageCap (Fintype.card Y) q := by
  rw [prEvent_map, prEvent_map]
  cases he : Q[o.1]? with
  | none =>
    refine le_add_right (le_of_eq (prEvent_congr _ _ _ ?_))
    intro f
    simp [score,he]
  | some e =>
    obtain ⟨t,m⟩ := e
    have hb := missing (h t m he)
    cases hbit : o.2 with
    | true =>
      refine le_add_right (le_of_eq (prEvent_congr _ _ _ ?_))
      intro f
      simp [score,he,hbit]
    | false =>
      exact (prEvent_congr _ _ (fun f => ¬ another emb t m f)
        (fun _ => by simp [score,he,hbit])).le.trans
        (hb.trans (add_le_add (le_of_eq (prEvent_congr _ _ _ fun _ => by simp [score,he])) le_rfl))

variable [SampleableType Y] {S : Type} (emb : Y → X) (p : ℕ)
    (P : OracleComp (firstSpec T X Y) S)
    (Q : S → OracleComp (unifSpec + ROSpec Unit (T × X) Y) (ℕ × Bool))

/-- A single full table throughout, including for the terminal test. -/
noncomputable def eager (pred : Bool) (f : T × X → Y) : ProbComp Bool := do
  let z ← (simulateQ (phase1E (iface emb p) f) P).run ([],[])
  let w ← simulateQ (roE f) (Q z.1)
  pure (score emb pred z.2.1 w f)

/-- Run both stages on the partial table, then fill only after the
index and prediction have been chosen. -/
noncomputable def delayed (pred : Bool) : ProbComp Bool :=
  (simulateQ (phase1₀ (iface emb p) ()) P).run (fun _ => none, [],[]) >>= fun z =>
    (simulateQ roImpl₀ (Q z.1)).run z.2.1 >>= fun w =>
      score emb pred z.2.2.1 w.1 <$> fillκ w.2

omit [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem delay_last (tbl : Tab T X Y) (s : S) (l : List (T × Y)) (pred : Bool) :
    (fillκ tbl >>= fun f => simulateQ (roE f) (Q s) >>= fun w =>
        pure (score emb pred l w f)) =ᵈ
      ((simulateQ roImpl₀ (Q s)).run tbl >>= fun w =>
        score emb pred l w.1 <$> fillκ w.2) := by
  have hR := Games.run_evalDistEq_of_step _ _ fillκ ro_step (Q s) tbl
  have hx := EvalDistEq.map hR (fun z => score emb pred l z.1 z.2)
  simpa only [run_simulateQ_readerImpl₀, map_bind, Functor.map_map, Function.comp_def,
    bind_pure_comp] using hx

omit [Fintype Y] [Nonempty Y] in
/-- The two orderings agree in distribution, separately for both scores.
Uses the VCVio simulation lemmas in Ideal/Games/Common.lean. -/
theorem delay (pred : Bool) :
    delayed emb p P Q pred =ᵈ ($ᵗ (T × X → Y) >>= eager emb p P Q pred) := by
  let I := iface (T := T) emb p
  have h₁ := Games.run_evalDistEq_of_step _ _ fillκ₁ (phase1_step I) P (fun _ => none, I.init)
  let tailE : S × ((T × X → Y) × Log T Y) → ProbComp Bool := fun z =>
    simulateQ (roE z.2.1) (Q z.1) >>= fun w => pure (score emb pred z.2.2.1 w z.2.1)
  calc
    _ =ᵈ ((simulateQ (phase1₀ I ()) P).run (fun _ => none, I.init) >>= fun z =>
          fillκ z.2.1 >>= fun f => tailE (z.1, (f,z.2.2))) :=
        EvalDistEq.bind_right _ fun z => (delay_last emb Q z.2.1 z.1 z.2.2.1 pred).symm
    _ = (((simulateQ (phase1₀ I ()) P).run (fun _ => none, I.init) >>= fun z =>
          (z.1, ·) <$> fillκ₁ z.2) >>= tailE) := by
        simp [fillκ₁,bind_assoc,bind_map_left]
    _ =ᵈ ((fillκ₁ (fun _ => none, I.init) >>= fun s =>
          (simulateQ (readerImpl (phase1E I)) P).run s) >>= tailE) :=
        EvalDistEq.bind_left h₁.symm _
    _ = _ := by
        simp only [fillκ₁, fillκ, bind_assoc, bind_map_left, run_simulateQ_readerImpl, tailE]
        rfl

theorem eager_bound (hinj : Function.Injective emb)
    (hp : P.IsQueryBoundP (IsROQuery Unit (T × X)) 0) (q : ℕ)
    (hq : ∀ s, (Q s).IsQueryBoundP (SmTcrExcl.IsRO₂Query Unit T X) q) :
    Pr{let b ← ($ᵗ (T × X → Y) >>= eager emb p P Q true)}[b = true] ≤
      Pr{let b ← ($ᵗ (T × X → Y) >>= eager emb p P Q false)}[b = true] + advantageCap (Fintype.card Y) q := by
  rw [← (delay emb p P Q true).prEvent_eq, ← (delay emb p P Q false).prEvent_eq]
  unfold delayed
  refine mix _ _ _ fun z hz => mix _ _ _ fun w hw => ?_
  refine score_le _ _ _ _ _ fun t m hm => ?_
  have hc := first_clean hinj p P hp _ cleaned z hz
  have h₀ := clean_ready hinj hc (List.mem_of_getElem? hm)
  simpa only [zero_add] using keep_ready h₀ (Q z.1) (hq z.1) w hw

end ShrincsSecurity.Ideal.ClassicalDspr
end
