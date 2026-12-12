module

public import ShrincsSecurity.Ideal.ClassicalDspr.Bound
public import ShrincsSecurity.Ideal.Extend.Figures

/-!
Certify the first integer at which bound52 reaches one, on the
logarithmic scale of Table 5. Compare it directly with Extend.boundG.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace ShrincsSecurity.Ideal.ClassicalDspr
open ShrincsSecurity.Concrete

/- The rational enclosures and logarithm certificates use the method of
Ideal/Extend/Figures.lean for the extended bound. -/
theorem mono52 : Monotone bound52 := by
  intro a b h
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [bound52, bound52]
  gcongr ?_ + ?_ + ?_
  · gcongr
  · exact itsrSl_mono (by omega)
  · gcongr

def hi (ξ : ℕ) : ℚ := (52 * ξ + 76239) / 2 ^ 128 + itsrSlQ (ξ + 1) + (ξ + 12) / 2 ^ 256
def lo (ξ : ℕ) : ℚ := (52 * ξ + 76239) / 2 ^ 128 + (ξ + 2) * gamLoQ + (ξ + 12) / 2 ^ 256

theorem upper52 (ξ : ℕ) : bound52 ξ ≤ hi ξ := by
  rw [bound52, hi]
  push_cast
  linarith [itsrSl_le_Q (ξ + 1)]

theorem lower52 (ξ : ℕ) : (lo ξ : ℝ) ≤ bound52 ξ := by
  rw [bound52, lo]
  push_cast
  linarith [add_two_mul_Gam_le_itsrSl ξ, add_two_mul_lo_le ξ]

def left52 : ℕ := 6516000000000000000000000000000000000
def right52 : ℕ := 6518000000000000000000000000000000000

theorem window : left52 < xiStar bound52 ∧ xiStar bound52 ≤ right52 :=
  xiStar_bracket mono52 (lt_one_of_Q (upper52 _) (by decide +kernel))
    (one_le_of_Q (lower52 _) (by decide +kernel))

/-- Logarithm of the first integer at which the formula reaches one.
The second interval describes the value at zero queries. -/
theorem figure52 :
    (122.29 ≤ Real.logb 2 (xiStar bound52) ∧ Real.logb 2 (xiStar bound52) ≤ 122.30) ∧
    (-111.79 ≤ Real.logb 2 (bound52 0) ∧ Real.logb 2 (bound52 0) ≤ -111.78) :=
  ⟨logb_xiStar_bracket window (N := 100) (by norm_num) 12229 12230 (by norm_num)
      (by norm_num) (by decide +kernel) (by decide +kernel),
    logb_bracket_of_Q (N := 100) (by norm_num) (-11179) (-11178) (by norm_num) (by norm_num)
      (by decide +kernel) (lower52 0) (upper52 0) (by decide +kernel)
      (by decide +kernel)⟩

/-- Direct comparison with the previous threshold for the existing boundG. -/
theorem improvement :
    0.05 ≤ Real.logb 2 (xiStar bound52) - Real.logb 2 (xiStar Extend.boundG) ∧
      Real.logb 2 (xiStar bound52) - Real.logb 2 (xiStar Extend.boundG) ≤ 0.06 :=
  logb_xiStar_sub_bracket window Extend.boundG_xiStar_mem (N := 100) (by norm_num) 5 6
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end ShrincsSecurity.Ideal.ClassicalDspr
end
