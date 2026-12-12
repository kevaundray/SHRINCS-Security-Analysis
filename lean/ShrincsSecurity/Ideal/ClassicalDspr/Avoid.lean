module

public import ShrincsSecurity.Ideal.Games.Common
public import ShrincsSecurity.Notions.Generic.Rows.HiddenValue

/-!
Count functions avoiding a given value on specified cells. Convert the
probability into a bound on the gain over the same-index baseline.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal TweakableHash

namespace ShrincsSecurity.Ideal.ClassicalDspr

open Finset
open scoped Classical

/-- The probability that a uniform table avoids a fixed value on every cell in S. -/
theorem avoid {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
    [SampleableType (D → Y)] (S : Finset D) (y : Y) :
    Pr{let f ← $ᵗ (D → Y)}[∀ x ∈ S, f x ≠ y] =
      ENNReal.ofReal (((Fintype.card Y : ℝ) - 1) / Fintype.card Y) ^ S.card := by
  let c : D → Finset Y := fun i => if i ∈ S then univ.erase y else univ
  have he : univ.filter (fun f : D → Y => ∀ x ∈ S, f x ≠ y) = Fintype.piFinset c := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [c, hi, h]
    · intro h i hi
      simpa [c, hi] using h i
  have hY : 1 ≤ Fintype.card Y := Fintype.card_pos
  have hp : 1 ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hn : (Fintype.card Y : ℝ) ≠ 0 := by linarith
  have hc (i : D) : ((c i).card : ℝ) / Fintype.card Y =
      if i ∈ S then ((Fintype.card Y : ℝ) - 1) / Fintype.card Y else 1 := by
    by_cases hi : i ∈ S
    · simp [c,hi,card_erase_of_mem (mem_univ y), Nat.cast_sub hY]
    · simp [c,hi,hn]
  rw [SampleableType.prEvent_uniformSample_eq_ofReal, he, Fintype.card_piFinset, Fintype.card_fun,
    ← ENNReal.ofReal_pow (div_nonneg (sub_nonneg.mpr hp) (by positivity))]
  apply congrArg ENNReal.ofReal
  push_cast
  have den : (Fintype.card Y : ℝ) ^ Fintype.card D = ∏ _ : D, (Fintype.card Y : ℝ) := by simp
  rw [den, ← Finset.prod_div_distrib (s := univ) (fun i => ((c i).card : ℝ)) (fun _ => (Fintype.card Y : ℝ))]
  simp_rw [hc]
  rw [← prod_filter]
  simp [div_pow]

theorem decay (n : ℝ) (hn : 1 ≤ n) (r : ℕ) :
    (n+r) * ((n-1)/n)^r ≤ n := by
  have hp : 0 < n := by linarith
  have ha : 0 ≤ (n-1)/n := by exact div_nonneg (by linarith) hp.le
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ ((n-1)/n) r, mul_comm (((n-1)/n)^r), ← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

noncomputable def rate (n q : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((q:ℝ)+1)/n)

/-- r unread alternatives suffice. The inequality is valid even for q ≥ n. -/
theorem bias {n r q : ℕ} (hn : 0 < n) (hr : n ≤ r + q + 1) :
    let u := ENNReal.ofReal (((n:ℝ)-1)/n) ^ r
    u + u ≤ 1 + rate n q := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha := div_nonneg (sub_nonneg.mpr h1) hp.le
  have hb : ((n:ℝ)-1)/n ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  let u : ℝ := (((n:ℝ)-1)/n)^r
  have hu : 0 ≤ u := pow_nonneg ha _
  have hv : u ≤ 1 := pow_le_one₀ ha hb
  have hd : ((n:ℝ)+r) * u ≤ n := decay _ h1 _
  have hm : (n:ℝ) ≤ r + (q:ℝ) + 1 := by exact_mod_cast hr
  have ht : u + u ≤ 1 + ((q:ℝ)+1)/n := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hm hu,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ (q:ℝ)+1 by positivity)]
  dsimp only [rate]
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_add hu hu,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ht

/-- Same-index score difference with all but n - 1 - q alternatives
pessimistically regarded as read. Subtraction in ℝ≥0∞ truncates at zero. -/
noncomputable def advantageCap (n q : ℕ) : ℝ≥0∞ :=
  let u := ENNReal.ofReal (((n:ℝ)-1)/n) ^ (n-1-q)
  u + u - 1

theorem cap_le_rate {n : ℕ} (hn : 0 < n) (q : ℕ) : advantageCap n q ≤ rate n q := by
  unfold advantageCap
  exact tsub_le_iff_left.mpr (bias hn (by omega))

/-- A quadratic refinement of decay. It suffices to certify the zero range
entirely by ordered-ring arithmetic, including at n = 2^128. -/
theorem decay₂ (n : ℝ) (hn : 1 ≤ n) (r : ℕ) :
    (2*n^2 + 2*n*r + (r:ℝ)^2) * ((n-1)/n)^r ≤ 2*n^2 := by
  have hp : 0 < n := by linarith
  have ha := div_nonneg (sub_nonneg.mpr hn) hp.le
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ ((n-1)/n) r, mul_comm (((n-1)/n)^r), ← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem cap_zero {n q : ℕ} (hn : 64 ≤ n) (hq : 4*q ≤ n) : advantageCap n q = 0 := by
  let r := n-1-q
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha := div_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (n:ℝ) by linarith)
  have hr : 47*(n:ℝ) ≤ 64*(r:ℝ) := by exact_mod_cast (show 47*n ≤ 64*r by omega)
  have h₁ : 47*(n:ℝ)*n ≤ 64*r*(n:ℝ) := mul_le_mul_of_nonneg_right hr (by positivity)
  have h₂ := pow_le_pow_left₀ (by positivity) hr 2
  have hc : 4*(n:ℝ)^2 ≤ 2*(n:ℝ)^2 + 2*n*r + (r:ℝ)^2 := by nlinarith
  have hu := (mul_le_mul_of_nonneg_right hc (pow_nonneg ha r)).trans (decay₂ _ hp _)
  have h : (((n:ℝ)-1)/n)^r + (((n:ℝ)-1)/n)^r ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)^2 by positivity)
    linarith
  unfold advantageCap
  apply tsub_eq_zero_of_le
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_add (pow_nonneg ha _) (pow_nonneg ha _)]
  exact ENNReal.ofReal_le_one.mpr h

theorem against_baseline (P : ℝ≥0∞) (hp : P ≤ 1) {n r q : ℕ} (hn : 0 < n)
    (hr : n ≤ r+q+1) (h : 1 - P ≤ ENNReal.ofReal (((n:ℝ)-1)/n)^r) :
    1 - P ≤ P + advantageCap n q := by
  have h₀ : 1 - P ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  apply (ENNReal.add_le_add_iff_left h₀).mp
  rw [← add_assoc, tsub_add_cancel_of_le hp]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : ENNReal.ofReal (((n:ℝ)-1)/n) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((div_le_iff₀ hn').mpr (by linarith))
  have h₂ := h.trans (pow_le_pow_of_le_one bot_le h₁ (show n - 1 - q ≤ r by omega))
  exact (add_le_add h₂ h₂).trans (tsub_le_iff_left.mp (le_refl (advantageCap n q)))

theorem mix {α : Type} (x : ProbComp α) (f g : α → ProbComp Bool) {δ : ℝ≥0∞}
    (h : ∀ a ∈ support x, Pr{let b ← f a}[b = true] ≤ Pr{let b ← g a}[b = true] + δ) :
    Pr{let b ← (x >>= f)}[b = true] ≤ Pr{let b ← (x >>= g)}[b = true] + δ := by
  let f' := fun a => if a ∈ support x then f a else g a
  have he : x >>= f = x >>= f' :=
    OracleComp.bind_congr_of_forall_mem_support x (fun a ha => by simp only [f', ite_eq_left ha])
  rw [he]
  have h' : ∀ a, Pr{let b ← f' a}[b = true] ≤ Pr{let b ← g a}[b = true] + δ := by
    intro a
    by_cases ha : a ∈ support x
    · simpa only [f', ite_eq_left ha] using h a ha
    · simpa only [f', ite_eq_right ha] using (le_add_right (le_refl (Pr{let b ← g a}[b = true])) : _ ≤ _ + δ)
  simpa only [prEvent, map_bind] using
    Notions.Generic.Rows.HiddenValue.prEvent_bind_le_bind_add x f' g (· = true) δ h'

end ShrincsSecurity.Ideal.ClassicalDspr
end
