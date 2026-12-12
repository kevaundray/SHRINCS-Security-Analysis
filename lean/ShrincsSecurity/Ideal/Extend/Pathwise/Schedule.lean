module

public import ShrincsSecurity.Ideal.Extend.Pathwise.Theorem

/-!
An adaptive two-call schedule. On one reply both calls are made
before the transition. On a different reply the second call comes later.
Fixed stage allowances require a total of at least three in this example.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical
namespace ShrincsSecurity.Ideal.Pathwise.Test
open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

section Witness
variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Inhabited Yt] [Inhabited Dg] [DecidableEq Yt]
  (yb : Yt → SLHDSA.Bytes vp.params.slParams.n) {Msg : Type}
  (x y : K × K × SLHDSA.Adrs) (a : Yt) (shape : Yt → Structure)
  (out : Yt → Msg × Shrincs.Sig (idealPr vp.params K Yt Dg MB yb))

local notation "S₁" => A1Spec K Yt Dg MB yb Msg
local notation "S₂" => A2Spec K Yt Dg MB yb Msg
local notation "P₁" => IsA1Prf K Yt Dg MB yb Msg
local notation "P₂" => IsA2Prf K Yt Dg MB yb Msg

/-- Always ask x. On the distinguished reply, ask y now. -/
def early : OracleComp S₁ (Structure × Bool) := do
  let u ← (S₁).query (.inr (.inr (.inl x)))
  if u = a then
    let v ← (S₁).query (.inr (.inr (.inl y)))
    pure (shape v, true)
  else pure (shape u, false)

/-- Otherwise ask y after the transition. -/
def late (done : Bool) : OracleComp S₂ (Msg × Shrincs.Sig (idealPr vp.params K Yt Dg MB yb)) :=
  if done then pure (out default) else do
    let v ← (S₂).query (.inl (.inr (.inl y)))
    pure (out v)

/-- The matching branch forces the first-stage allotment to be at least two. -/
theorem earlyNeedsTwo {n : ℕ}
    (h : (early (Dg := Dg) (Msg := Msg) (MB := MB) yb x y a shape).IsQueryBoundP P₁ n) :
    2 ≤ n := by
  unfold early at h
  rw [isQueryBoundP_query_bind_iff] at h
  have h' := h.2 a
  simp only [IsA1Prf, ↓reduceIte, isQueryBoundP_query_bind_iff] at h'
  have := h'.1.resolve_left (by simp)
  omega

/-- The other branch is reachable for any distinct reply b. -/
theorem lateReachable (b : Yt) (hb : b ≠ a) :
    (shape b, false) ∈ support (early (Dg := Dg) (Msg := Msg) (MB := MB) yb x y a shape) := by
  unfold early
  simp only [support_bind, Set.mem_iUnion]
  exact ⟨b, by simp, by simp [hb]⟩

/-- Even checking the second stage only on reachable states cannot save the fixed split.
The two fixed allowances would have to add up to at least three. -/
theorem staticNeedsThree (b : Yt) (hb : b ≠ a) {n total : ℕ} (hn : n ≤ total)
    (he : (early (Dg := Dg) (Msg := Msg) (MB := MB) yb x y a shape).IsQueryBoundP P₁ n)
    (hl : ∀ z ∈ support (early (Dg := Dg) (Msg := Msg) (MB := MB) yb x y a shape),
      (late (Dg := Dg) yb y out z.2).IsQueryBoundP P₂ (total - n)) : 3 ≤ total := by
  have := earlyNeedsTwo yb x y a shape he
  have h := hl _ (lateReachable yb x y a shape b hb)
  simp only [late, Bool.false_eq_true, ↓reduceIte, isQueryBoundP_query_bind_iff] at h
  have := h.1.resolve_left (by simp [IsA2Prf])
  omega

end Witness
def exampleSchedule {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
    [Inhabited Yt] [Inhabited Dg] [DecidableEq Yt]
    (yb : Yt → SLHDSA.Bytes vp.params.slParams.n) {Msg : Type}
    (x y : K × K × SLHDSA.Adrs) (a : Yt) (shape : Yt → Structure)
    (out : Yt → Msg × Shrincs.Sig (idealPr vp.params K Yt Dg MB yb))
    {L : ℕ} (size : ∀ v, (shape v).anchors.card ≤ L)
    (tag : ∀ v, (shape v).tag < 2 ^ 32) :
    IdealForgerA K Yt Dg MB yb Msg 0 0 0 L 3 where
  State := Bool
  chooseShape := early yb x y a shape
  forge done _ _ := late yb y out done
  th₁ := 0
  hsl₁ := 0
  sro₁ := 0
  prf₁ := 2
  prfMsg₁ := 0
  th₁Bound := by
    simp [early, isQueryBoundP_query_bind_iff, IsA1Th]
    intro u
    split <;> simp [IsA1Th]
  hsl₁Bound := by
    simp [early, isQueryBoundP_query_bind_iff, IsA1Hsl]
    intro u
    split <;> simp [IsA1Hsl]
  sro₁Bound := by
    simp [early, isQueryBoundP_query_bind_iff, IsA1Sro]
    intro u
    split <;> simp [IsA1Sro]
  prf₁Bound := by
    simp [early, isQueryBoundP_query_bind_iff, IsA1Prf]
    intro u
    split <;> simp [IsA1Prf]
  prfMsg₁Bound := by
    simp [early, isQueryBoundP_query_bind_iff, IsA1PrfMsg]
    intro u
    split <;> simp [IsA1PrfMsg]
  th₁_le := by decide
  hsl₁_le := by decide
  sro₁_le := by decide
  prf₁_le := by decide
  prfMsg₁_le := by decide
  signBound d _ _ := by cases d <;> simp [late, IsA2Sign]
  slSignBound d _ _ := by cases d <;> simp [late, IsA2SlSign]
  sroBound d _ _ := by cases d <;> simp [late, IsA2Sro]
  thBound d _ _ := by cases d <;> simp [late, IsA2Th]
  hslBound d _ _ := by cases d <;> simp [late, IsA2Hsl]
  prfBound d _ _ := by cases d <;> simp [late, IsA2Prf]
  prfMsgBound d _ _ := by cases d <;> simp [late, IsA2PrfMsg]
  anchors_le z hz := by
    simp only [early, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, _, hz⟩ := hz
    split at hz
    · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, _, rfl⟩ := hz
      exact fun _ => size v
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact fun _ => size u
  tag_lt z hz := by
    simp only [early, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, _, hz⟩ := hz
    split at hz
    · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, _, rfl⟩ := hz
      exact tag v
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact tag u

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Inhabited Yt] [Inhabited Dg] [DecidableEq Yt]
  (yb : Yt → Bytes vp.params.slParams.n) {Msg : Type}
  (x y : K × K × Adrs) (a : Yt) (shape : Yt → Structure)
  (out : Yt → Msg × Shrincs.Sig (idealPr vp.params K Yt Dg MB yb))
  {L : ℕ} (size : ∀ v, (shape v).anchors.card ≤ L) (tag : ∀ v, (shape v).tag < 2 ^ 32)

local notation "C₁" => cost1 K Yt Dg MB yb Msg
local notation "C₂" => cost2 K Yt Dg MB yb Msg
local notation "A" => exampleSchedule yb x y a shape out size tag

def tally (n : ℕ) : Counts := fun j => if j = .prf then n else 0

omit [DecidableEq Yt] in
theorem tick1 (v : K × K × Adrs) (n : ℕ) :
    tick C₁ (tally n) (.inr (.inr (.inl v))) = tally (n+1) := by
  funext j
  cases j <;> rfl

omit [DecidableEq Yt] in
theorem tick2 (v : K × K × Adrs) (n : ℕ) :
    tick C₂ (tally n) (.inl (.inr (.inl v))) = tally (n+1) := by
  funext j
  cases j <;> rfl

theorem first_count (z : (Structure × Bool) × Counts)
    (hz : z ∈ support (meter C₁ (early yb x y a shape) 0)) :
    z.2 = if z.1.2 then tally 2 else tally 1 := by
  have zero : (0 : Counts) = tally 0 := by funext j; cases j <;> rfl
  unfold early at hz
  simp only [zero,meter_ask,tick1,support_bind,Set.mem_iUnion] at hz
  obtain ⟨u, _, hz⟩ := hz
  split at hz
  · simp only [meter_ask,tick1,meter_pure,support_bind,Set.mem_iUnion,support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · simp only [meter_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    rfl

omit [DecidableEq Yt] in
theorem second_count (done : Bool) (z)
    (hz : z ∈ support (meter C₂ (late yb y out done)
      (if done then tally 2 else tally 1))) : z.2 = tally 2 := by
  cases done
  · simp only [late,Bool.false_eq_true,↓reduceIte,meter_ask,tick2,meter_pure,support_bind,
      Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    rfl
  · simp only [late,↓reduceIte,meter_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    rfl

variable [Fintype K] [DecidableEq K] [SampleableType K] [Fintype Yt] [SampleableType Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] (enc : MsgEnc Msg)

/-- Every run stays within two. Only a run ending in rejection can use one. -/
theorem all_runs (z : Bool × Counts) (hz : z ∈ support (measured enc (forgetCaps A))) :
    z.2 = tally 2 ∨ (z.1 = false ∧ z.2 = tally 1) := by
  rw [measured, support_bind] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have h := first_count (Dg := Dg) (Msg := Msg) (MB := MB) yb x y a shape w.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hw)
  rcases middle_support enc _ _ _ _ z hz with he | ⟨e,he⟩
  · subst z
    change w.1.2 = tally 2 ∨ (false = false ∧ w.1.2 = tally 1)
    rw [h]
    split
    · exact .inl rfl
    · exact .inr ⟨rfl,rfl⟩
  · simp only [support_bind, Set.mem_iUnion] at he
    obtain ⟨u,hu,hz⟩ := he
    rw [support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    have h' := mem_support_of_mem_support_simulateQ_run _ _ _ hu
    rw [h] at h'
    exact .inl (second_count yb y out w.1.1.2 u.1 h')

theorem at_two (z : Bool × Counts) (hz : z ∈ support (measured enc (forgetCaps A)))
    (ok : z.1 = true) : z.2 = tally 2 := by
  rcases all_runs yb x y a shape out size tag enc z hz with he | ⟨he,_⟩
  · exact he
  · exact (Bool.false_ne_true (he.symm.trans ok)).elim

variable [Fintype Msg] [Nontrivial Msg]
variable (hinj : Function.Injective yb)
    (hn : vp.params.n = 128) (hw : vp.params.w = 16) (hV1 : Complexity.Vsf vp.params = 497)
    (hV2 : Slhdsa.Vsl vp.params = 2741) (hp : 0 < Grinding.pSum vp.params)
    (heps : Grinding.epsGc vp.params < 1 / 2 ^ 994)
    (hWsf : SfWordsFit vp.params) (hWsl : SlWordsFit vp.params.slParams)
    (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    (hK : Fintype.card K = 2 ^ 128) (hcard : Fintype.card Yt = 2 ^ 128)
    (hdig : Fintype.card Dg = 2 ^ 256) (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    (hdspr : ∀ q : ℕ, dspr q ≤ ENNReal.ofReal (Concrete.dsprRow q))
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)

include hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK hcard hdig henc hfit
  hconj hdspr hh hk ha

/-- A concrete regression for the original success expression and all
three numerical conclusions. The record carries cap three, each bound uses two. -/
theorem recovered :
    trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG 2) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.fullBound L 2) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L 2) := by
  refine actual_game enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit hconj hdspr hh hk ha A 0 2 (qsl := 0) (by decide) ?_
  intro z hz hz'
  have he := at_two yb x y a shape out size tag enc z hz hz'
  rw [he]
  decide

end ShrincsSecurity.Ideal.Pathwise.Test
end
