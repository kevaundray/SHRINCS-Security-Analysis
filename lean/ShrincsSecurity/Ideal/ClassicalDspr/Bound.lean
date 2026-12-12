module

public import ShrincsSecurity.Ideal.ClassicalDspr.Theorem

/-!
Use the zero-advantage range at the reduction's actual query count
to reduce the numerator of the classical ideal bound.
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

/-- Keep the existing ITSR and digest terms. The linear numerator is
47ξ + 76239 from idealBound, 2ξ for keys and at most 3ξ before the split. -/
noncomputable def bound52 (ξ : ℕ) : ℝ :=
  (52 * ξ + 76239) / 2 ^ 128 + Concrete.itsrSl (ξ + 1) + (ξ + 12) / 2 ^ 256

theorem bound52_lt_boundG (ξ : ℕ) : bound52 ξ < Extend.boundG ξ := by
  unfold bound52 Extend.boundG
  apply add_lt_add_left
  apply add_lt_add_left
  exact div_lt_div_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) ξ]) (by positivity)

/-- If the reduction used more than one quarter of the alphabet then even
the smaller formula is at least one. Otherwise the DSPR term vanishes. -/
theorem ideal52 {qh ξ q₁ : ℕ} (hqh : qh ≤ ξ) (hq₁ : q₁ ≤ 3 * ξ)
    {itsr εgc s : ℝ≥0∞} (hitsr : itsr ≤ ENNReal.ofReal (Concrete.itsrSl (ξ + 1)))
    (hgc : εgc ≤ ENNReal.ofReal (1 / 2 ^ 994)) (hs : s ≤ 1)
    (h : s ≤ idealBound (2 ^ 128) (2 ^ 256) 16 497 2741 qh ξ itsr
        (ClassicalDspr.advantageCap (2^128) (ξ + 2741)) εgc +
        (ξ : ℝ≥0∞) / 2 ^ 128 + (ξ : ℝ≥0∞) / 2 ^ 128 + (q₁ : ℝ≥0∞) / 2 ^ 128) :
    s ≤ ENNReal.ofReal (bound52 ξ) := by
  have hi : 0 ≤ Concrete.itsrSl (ξ + 1) :=
    (mul_nonneg (by positivity) Concrete.Gam_nonneg).trans (Concrete.mul_Gam_le_itsrSl _)
  by_cases hq : 4 * (ξ + 2741) ≤ 2 ^ 128
  case neg =>
    refine hs.trans (ENNReal.one_le_ofReal.mpr ?_)
    have hhigh : (2:ℝ)^128 ≤ 52*ξ + 76239 := by
      exact_mod_cast (show 2^128 ≤ 52*ξ + 76239 by omega)
    unfold bound52
    exact (one_le_div (by positivity) |>.mpr hhigh).trans
      ((le_add_of_nonneg_right hi).trans (le_add_of_nonneg_right (by positivity)))
  rw [ClassicalDspr.cap_zero (by decide) hq] at h
  have h3 : (q₁ : ℝ≥0∞) / 2 ^ 128 ≤ ENNReal.ofReal (3 * ξ / 2 ^ 128) := by
    rw [div_eq_mul_inv, natCast_mul_inv_two_pow]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by exact_mod_cast hq₁) (by positivity))
  have hk' : (ξ : ℝ≥0∞) / 2 ^ 128 = ENNReal.ofReal ((ξ : ℝ) / 2 ^ 128) := by
    rw [div_eq_mul_inv, natCast_mul_inv_two_pow]
  have hb := (idealBound_shrincs_le hqh itsr 0 εgc).trans
    (add_le_add (add_le_add (add_le_add le_rfl hitsr) le_rfl) hgc)
  refine h.trans ((add_le_add (add_le_add (add_le_add hb hk'.le) hk'.le) h3).trans ?_)
  rw [add_zero]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h994 : (1 : ℝ) / 2 ^ 994 ≤ 10 / 2 ^ 256 :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  unfold bound52
  generalize (1 : ℝ) / 2 ^ 994 = e at h994 ⊢
  linarith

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

/-- A strictly smaller right-hand side at all budgets for the existing
original classical ideal experiment. -/
theorem tighter
    {qs qsl qh L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40) (hqh : qh ≤ ξ)
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (bound52 ξ) := by
  refine ideal52 hqh (q₁ := (A.relaxSl hqsl).q₁) (A.q₁_le.trans (by omega))
    (itsr := ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k
      (2 ^ vp.sl.params.a) (2 ^ 40) (2 ^ 128) ξ)) ?_
    (ENNReal.ofReal_le_ofReal heps.le) (prEvent_le_one _) ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hh, hk, ha]
    exact Concrete.itsrSl_mono (Nat.le_succ ξ)
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  rw [← trueSuccA_relaxSl enc A hqsl]
  have hg := general enc hinj hcard' hdig' hp henc hfit hWsf hWsl hlsf hab hlsf2
    (A.relaxSl hqsl)
  rw [hK, hcard, hdig, hV1, hV2, hw] at hg
  have e1 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rwa [e1, e2] at hg

end ShrincsSecurity.Ideal.ClassicalDspr
end
