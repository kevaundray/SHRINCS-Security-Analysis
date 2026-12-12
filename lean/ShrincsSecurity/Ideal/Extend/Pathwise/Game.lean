module

public import ShrincsSecurity.Ideal.Extend.Pathwise.Stages

/-!
Instrument the two stages of the ideal experiment. Erasing the
counters preserves the original distribution. The stopped computation
retains every successful run that stays within the limits.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal.Pathwise
open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) pathDecEq3 :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

variable {qs qsl qh L ξ : ℕ}

local notation "C₁" => cost1 K Yt Dg MB yb Msg
local notation "C₂" => cost2 K Yt Dg MB yb Msg
local notation "σ₁" => ASt (vp := vp) K Yt Dg MB Msg
local notation "σ₂" => BigStA K Yt Dg MB yb Msg
local notation "S₂" => A2Spec K Yt Dg MB yb Msg
local notation "Output" => Msg × Shrincs.Sig I
local notation "Key" => Shrincs.PK I × Shrincs.SK I × ℕ

variable (K Yt Dg MB yb Msg) in
structure Scene where
  key : Key
  impl : QueryImpl S₂ (StateT σ₂ ProbComp)
  init : σ₂

local notation "Env" => Scene K Yt Dg MB yb Msg

/-- The middle of the original experiment, with the final continuation and
the value for an invalid shape supplied as arguments. -/
noncomputable def middle {α : Type} (S : Structure) (z : σ₁) (bad : α)
    (F : Env → ProbComp α) : ProbComp α := do
  have := (scheme I Msg enc).decValidShape
  if ¬ (scheme I Msg enc).ValidShape S then return bad
  else
    let skSeed ← $ᵗ (K × PrfTab K Yt)
    let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
    let k ← $ᵗ K
    let s ← sliceAt z.1.C k
    let skS := (skSeed.1, patchP z.2 skSeed.1 skSeed.2)
    let skM := (skPrf.1, patchM z.2 skPrf.1 skPrf.2)
    let key := keyOf S skS skM (mkSeed k s)
    let h := a2Impl K Yt Dg MB yb Msg key.1.1.k
      (kAnsH K Yt Dg MB skS.1 skM.1 skS.2 skM.2)
    F ⟨key, bigA enc key.2.1 key.1.1 h,
        (z, ((key.2.2, []), progC z.1.T (mkSeed k s)))⟩

def visible (e : Env) : K × Yt × Yt := (e.key.1.1.k, e.key.1.2.1, e.key.1.2.2)

/-- The verification and freshness bit in run_tailA. -/
noncomputable def finalBit (e : Env) (z : (Output) × σ₂) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (Fxmss.Rom.roSpec I (BMsg I Msg)).romImpl
    (do
      let ok ← (scheme I Msg enc).verify e.key.1 z.1.1 z.1.2
      return (ok && !(decide (z.1.1 ∈ z.2.2.1.2))))).run z.2.2.2

noncomputable def plain (P : Plan K Yt Dg MB yb Msg L) : ProbComp Bool :=
  (simulateQ (a1Impl K Yt Dg MB yb Msg) P.chooseShape).run
    (GSt.init K Yt Dg MB Msg, KSt.init K Yt MB) >>= fun z =>
      middle enc z.1.1 z.2 false fun e =>
        (simulateQ e.impl (P.forge z.1.2 z.1.1 (visible e))).run e.init >>= finalBit enc e

def forgetCaps (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    Plan K Yt Dg MB yb Msg L where
  State := A.State
  chooseShape := A.chooseShape
  forge := A.forge
  anchors_le := A.anchors_le
  tag_lt := A.tag_lt

/-- The comparison retains the existing game and success condition. -/
theorem original (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    gameA enc A = plain enc (forgetCaps A) := by
  unfold gameA plain
  apply bind_congr
  intro z
  unfold middle
  dsimp only [forgetCaps]
  split
  · rfl
  refine bind_congr fun p => bind_congr fun m => bind_congr fun k => bind_congr fun s => ?_
  let skS := (p.1, patchP z.2.2 p.1 p.2)
  let skM := (m.1, patchM z.2.2 m.1 m.2)
  rw [run_tailA enc (keyOf z.1.1 skS skM (mkSeed k s))
    (fun k' => a2Impl K Yt Dg MB yb Msg k' (kAnsH K Yt Dg MB skS.1 skM.1 skS.2 skM.2))
    (A.forge z.1.2 z.1.1) z.2 (progC z.2.1.T (mkSeed k s)), bind_assoc]
  apply bind_congr
  intro a
  simp only [finalBit, bind_pure_comp]
  rfl

theorem middle_map {α β : Type} (S : Structure) (z : σ₁) (bad : α)
    (F : Env → ProbComp α) (f : α → β) :
    f <$> middle enc S z bad F = middle enc S z (f bad) (fun e => f <$> F e) := by
  unfold middle
  dsimp only
  split <;> simp only [map_pure, map_bind]

theorem middle_le {α β : Type} (S : Structure) (z : σ₁) (bad : α) (bad' : β)
    (F : Env → ProbComp α) (G : Env → ProbComp β) (p : α → Prop) (q : β → Prop)
    (h₀ : ¬ p bad)
    (h : ∀ e, Pr{let x ← F e}[p x] ≤ Pr{let x ← G e}[q x]) :
    Pr{let x ← middle enc S z bad F}[p x] ≤ Pr{let x ← middle enc S z bad' G}[q x] := by
  unfold middle
  dsimp only
  split
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
    intro v hv
    simp only [support_pure, Set.mem_singleton_iff] at hv
    exact hv.symm ▸ h₀
  repeat' refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun _ _ => ?_
  exact h _

theorem middle_support {α : Type} (S : Structure) (z : σ₁) (bad : α)
    (F : Env → ProbComp α) (u : α) (hu : u ∈ support (middle enc S z bad F)) :
    u = bad ∨ ∃ e, u ∈ support (F e) := by
  unfold middle at hu
  dsimp only at hu
  split at hu
  · exact .inl (by simpa using hu)
  · simp only [support_bind, Set.mem_iUnion] at hu
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hu
    exact .inr ⟨_,h⟩

/-- An instrumented copy that records all calls and never stops early. -/
noncomputable def measured (P : Plan K Yt Dg MB yb Msg L) : ProbComp (Bool × Counts) :=
  (simulateQ (a1Impl K Yt Dg MB yb Msg) (meter C₁ P.chooseShape 0)).run
    (GSt.init K Yt Dg MB Msg, KSt.init K Yt MB) >>= fun z =>
      middle enc z.1.1.1 z.2 (false,z.1.2) fun e =>
        (simulateQ e.impl (meter C₂ (P.forge z.1.1.2 z.1.1.1 (visible e)) z.1.2)).run e.init
          >>= fun w => (fun ok => (ok,w.1.2)) <$> finalBit enc e (w.1.1,w.2)

theorem erase {ι α σ : Type} {spec : OracleSpec ι}
    (cost : Kind → ι → Prop) [∀ j, DecidablePred (cost j)]
    (impl : QueryImpl spec (StateT σ ProbComp)) (P : OracleComp spec α) (c : Counts) (s : σ) :
    (simulateQ impl P).run s =
      (fun z => (z.1.1,z.2)) <$> (simulateQ impl (meter cost P c)).run s := by
  calc
    _ = (simulateQ impl (Prod.fst <$> meter cost P c)).run s := by rw [forget]
    _ = _ := by rw [simulateQ_map, StateT.run_map]

/-- Forgetting the seven counters exactly recovers the original computation. -/
theorem erase_measured (P : Plan K Yt Dg MB yb Msg L) :
    Prod.fst <$> measured enc P = plain enc P := by
  unfold measured plain
  rw [erase C₁ _ P.chooseShape 0, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  rw [middle_map]
  apply congrArg (middle enc _ _ false)
  funext e
  rw [erase C₂ _ (P.forge _ _ _) z.1.2, bind_map_left, map_bind]
  refine bind_congr fun w => ?_
  rw [Functor.map_map]
  exact id_map _

theorem erase_gameA (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    Prod.fst <$> measured enc (forgetCaps A) = gameA enc A :=
  (erase_measured enc _).trans (original enc A).symm

def Good (Λ : Counts) (z : Bool × Counts) : Prop := z.1 = true ∧ z.2 ≤ Λ

/-- Count all original successes whose cumulative counts meet the caps. The
stopped procedure may also score on an over-budget path, which is harmless
for this one-sided comparison. -/
theorem within_le_stopped (P : Plan K Yt Dg MB yb Msg L) (qs qsl b : ℕ) :
    Pr{let z ← measured enc P}[Good (limits qs qsl b) z] ≤
      trueSuccA enc (stopped P qs qsl b) := by
  rw [trueSuccA, original]
  unfold measured plain
  dsimp only [forgetCaps, stopped]
  rw [simulateQ_map, StateT.run_map, bind_map_left]
  refine cut_dominates C₁ (limits qs qsl b) P.chooseShape _ 0 _ _ _ _ _ ?_ ?_
  · intro z over
    apply prEvent_eq_zero_of_forall_mem_support
    intro y hy hwin
    rcases middle_support enc _ _ _ _ y hy with he | ⟨e,he⟩
    · subst y
      exact over hwin.2
    · simp only [support_bind, Set.mem_iUnion] at he
      obtain ⟨w, hw, h⟩ := he
      rw [support_map] at h
      obtain ⟨ok, _, rfl⟩ := h
      have hh := mem_support_of_mem_support_simulateQ_run _ _ _ hw
      exact over ((grows C₂ _ _ _ hh).trans hwin.2)
  · intro z
    refine middle_le enc _ _ _ _ _ _ _ _ (fun h => Bool.false_ne_true h.1) ?_
    intro e
    rw [simulateQ_map, StateT.run_map, bind_map_left]
    refine cut_dominates C₂ (limits qs qsl b) _ _ _ _ _ _ _ _ ?_ ?_
    · intro w over
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ hwin => over hwin.2
    · intro w
      rw [prEvent_map]
      exact prEvent_mono_of_support _ _ _ (fun _ _ hwin => hwin.1)

end ShrincsSecurity.Ideal.Pathwise
end
