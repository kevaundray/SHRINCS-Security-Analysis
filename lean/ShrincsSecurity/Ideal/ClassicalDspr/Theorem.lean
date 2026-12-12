module

public import ShrincsSecurity.Ideal.ClassicalDspr.Game
public import ShrincsSecurity.Ideal.Extend.TheoremAll

/-!
Apply the proved SM-DSPR row to the general and concrete forms of
Theorem 4.1 for IdealForgerA. The existing theorems still accept other rows.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal.ClassicalDspr

open Scheme Shrincs Complexity
open SLHDSA (Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] [Nontrivial Msg] (enc : MsgEnc Msg)

/-- The general ideal-model theorem with the classical DSPR term proved. -/
theorem general (hinj : Function.Injective yb)
    (hcard : Fintype.card Yt = 2 ^ vp.params.n)
    (hdig : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n)) (hp : 0 < Grinding.pSum vp.params)
    (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc) (hWsf : SfWordsFit vp.params)
    (hWsl : SlWordsFit vp.params.slParams) (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    {qs qsl qh L ξ : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤
      idealBound (Fintype.card Yt) (Fintype.card Dg) vp.params.w (Complexity.Vsf vp.params)
          (Slhdsa.Vsl vp.params) qh ξ
          (ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k (2 ^ vp.sl.params.a)
            qsl (Fintype.card Yt) ξ))
          (ClassicalDspr.advantageCap (Fintype.card Yt) (ξ + Slhdsa.Vsl vp.params))
          (ENNReal.ofReal (Grinding.epsGc vp.params)) +
        (ξ : ℝ≥0∞) / Fintype.card K + (ξ : ℝ≥0∞) / Fintype.card K +
        (A.q₁ : ℝ≥0∞) / Fintype.card K :=
  theorem_4_1_ideal_all enc hinj hcard hdig hp henc hfit hWsf hWsl hlsf hab hlsf2
    (ClassicalDspr.power_bound (yb := yb)) A

variable (hinj : Function.Injective yb)
    (hn : vp.params.n = 128) (hw : vp.params.w = 16) (hV1 : Complexity.Vsf vp.params = 497)
    (hV2 : Slhdsa.Vsl vp.params = 2741) (hp : 0 < Grinding.pSum vp.params)
    (heps : Grinding.epsGc vp.params < 1 / 2 ^ 994)
    (hWsf : SfWordsFit vp.params) (hWsl : SlWordsFit vp.params.slParams)
    (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    (hK : Fintype.card K = 2 ^ 128) (hcard : Fintype.card Yt = 2 ^ 128)
    (hdig : Fintype.card Dg = 2 ^ 256) (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc)
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)

include hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK hcard hdig henc hfit hh hk ha

/-- The three concrete conclusions at the original budgets. -/
theorem numerical {qs qsl qh L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40) (hqh : qh ≤ ξ)
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG ξ) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.fullBound L ξ) ∧
    trueSuccA enc A ≤ ENNReal.ofReal (Concrete.Sharp.fullBoundSharp L ξ) := by
  have hb := theorem_4_1_ideal_all_le_boundG enc hinj hn hw hV1 hV2 hp heps hWsf hWsl hlsf hab hlsf2 hK
    hcard hdig henc hfit
    (ClassicalDspr.classical (yb := yb)) (ClassicalDspr.rate_le hcard) hh hk ha hqsl hqh A
  exact ⟨hb, hb.trans (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBound L ξ)),
    hb.trans (ENNReal.ofReal_le_ofReal (Extend.boundG_le_fullBoundSharp L ξ))⟩

end ShrincsSecurity.Ideal.ClassicalDspr
end
