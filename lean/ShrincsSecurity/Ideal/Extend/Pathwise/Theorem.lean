module

public import ShrincsSecurity.Ideal.Extend.Pathwise.Game

/-!
Bound success using cumulative counts along each execution.
The two stages can share a budget without committing to a split.
Only successful runs need to stay within the limits.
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

variable {qs qsl qh L ξ : ℕ}

/-- Total number of direct calls over both stages. Coins and the two
signing counts are separate from this total. -/
def direct (c : Counts) : ℕ := c .th + c .hsl + c .sro + c .prf + c .prfMsg

theorem total_suffices {c : Counts} (hd : direct c ≤ ξ) (hs : c .sign ≤ qs)
    (hl : c .slSign ≤ qsl) : c ≤ limits qs qsl ξ := by
  unfold direct at hd
  intro j
  cases j <;> simp only [limits] <;> omega

/-- An exact split of the event. Excess runs that fail never need to be charged. -/
theorem plus_overflow (D : ProbComp (Bool × Counts)) (Λ : Counts) :
    Pr{let b ← Prod.fst <$> D}[b = true] ≤ Pr{let z ← D}[Good Λ z] +
      Pr{let z ← D}[z.1 = true ∧ ¬ z.2 ≤ Λ] := by
  rw [prEvent_map]
  refine (prEvent_mono_of_support D _ _ ?_).trans (prEvent_or_le D _ _)
  intro z _ h
  by_cases hh : z.2 ≤ Λ
  · exact .inl ⟨h,hh⟩
  · exact .inr ⟨h,hh⟩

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

/-- For arbitrary programs without any query bounds, the mass of successful
runs that meet the seven caps is at most the original numerical bound. -/
theorem within_bound (P : Plan K Yt Dg MB yb Msg L)
    (qs ξ : ℕ) (hqsl : qsl ≤ 2 ^ 40) :
    Pr{let z ← measured enc P}[Good (limits qs qsl ξ) z] ≤
      ENNReal.ofReal (Extend.boundG ξ) := by
  exact (within_le_stopped enc P qs qsl ξ).trans
    (residual_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
      hcard hdig henc hfit hconj hdspr hh hk ha hqsl (stopped P qs qsl ξ)
      ⟨rfl,rfl,rfl⟩ (stopped_residual P qs qsl ξ))

/-- Even a possible excess only costs its joint probability with success. -/
theorem excess_bound (P : Plan K Yt Dg MB yb Msg L)
    (qs ξ : ℕ) (hqsl : qsl ≤ 2 ^ 40) :
    Pr{let b ← plain enc P}[b = true] ≤ ENNReal.ofReal (Extend.boundG ξ) +
      Pr{let z ← measured enc P}[z.1 = true ∧ ¬ z.2 ≤ limits qs qsl ξ] := by
  rw [← erase_measured]
  exact (plus_overflow _ _).trans (add_le_add
    (within_bound enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
      hcard hdig henc hfit hconj hdspr hh hk ha P qs ξ hqsl) le_rfl)

/-- No fixed splits. Only successful supported runs must meet the caps. -/
theorem pathwise_bound (P : Plan K Yt Dg MB yb Msg L)
    (qs ξ : ℕ) (hqsl : qsl ≤ 2 ^ 40)
    (fits : ∀ z ∈ support (measured enc P), z.1 = true → z.2 ≤ limits qs qsl ξ) :
    Pr{let b ← plain enc P}[b = true] ≤ ENNReal.ofReal (Extend.boundG ξ) := by
  rw [← erase_measured, prEvent_map]
  exact (prEvent_mono_of_support _ _ _ (fun z hz h => And.intro h (fits z hz h))).trans
    (within_bound enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
      hcard hdig henc hfit hconj hdspr hh hk ha P qs ξ hqsl)

/-- Applies directly to the original success probability, with
arbitrary outer record ceilings. Only the actual totals determine ξ. -/
theorem actual_game {Q S H X : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg Q S H L X)
    (qs ξ : ℕ) (hqsl : qsl ≤ 2 ^ 40)
    (fits : ∀ z ∈ support (measured enc (forgetCaps A)), z.1 = true →
      direct z.2 ≤ ξ ∧ z.2 .sign ≤ qs ∧ z.2 .slSign ≤ qsl) :
    trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG ξ) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.fullBound L ξ) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) := by
  have hb : trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG ξ) := by
    rw [trueSuccA, original]
    refine pathwise_bound enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
      hcard hdig henc hfit hconj hdspr hh hk ha (forgetCaps A) qs ξ hqsl ?_
    intro z hz h
    obtain ⟨hd,hs,hl⟩ := fits z hz h
    exact total_suffices hd hs hl
  exact ⟨hb, hb.trans (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBound L ξ)),
    hb.trans (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBoundSharp L ξ))⟩

end ShrincsSecurity.Ideal.Pathwise
end
