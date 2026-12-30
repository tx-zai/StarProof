import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The signed denominator comparison of §8. The analytic estimates are explicit
inputs. For the last logarithmic bound we use two tangent lines instead of
differentiating an auxiliary max. -/
namespace StarProof
open Real

theorem small_coefficient (q : ℝ) : q * (1-q) ≤ 7/40 * (1+q) := by
  nlinarith [sq_nonneg (80*q-33)]

/-- Quantitative bound used on the entire possible denominator ratio interval. -/
theorem log_bound {v : ℝ} (hv : 1 ≤ v) (hmax : v ≤ 9/2) :
    v - 1 ≤ 27/8 * log v := by
  have hv0 : 0 < v := by linarith
  have hlog := log_nonneg hv
  by_cases h : v ≤ 3
  · have hh := log_le_sub_one_of_pos (inv_pos.mpr hv0)
    rw [log_inv] at hh
    have tt := mul_le_mul_of_nonneg_right hh hv0.le
    rw [sub_mul, inv_mul_cancel₀ hv0.ne', one_mul] at tt
    nlinarith
  · have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 2/v by positivity)
    rw [log_div (by norm_num) hv0.ne'] at h1
    have h2 := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h2
    have h3 : 3/2 - log v ≤ 2/v := by linarith
    have h4 := (le_div_iff₀ hv0).mp h3
    apply le_of_mul_le_mul_right _ hv0
    nlinarith [mul_nonneg (show 0 ≤ v-3 by linarith) (show 0 ≤ 9/2-v by linarith)]

/-- §8.2. The two elementary denominator estimates have no dependence on j
other than the split j = 2 versus j ≥ 3. -/
theorem ratio_bound {r p j m v : ℝ} (hr : 1 ≤ r) (hp : p ≤ 2)
    (hj : j = 2 ∨ 3 ≤ j) (hm : 2*j ≤ m)
    (hrj : r ≤ (j+1)/(j-1))
    (hv : v ≤ max ((j-1)*r^p/j) ((m-j+1)/(m-j))) : v ≤ 9/2 := by
  have hj2 : 2 ≤ j := by rcases hj with h|h <;> linarith
  have hj0 : 0 < j := by linarith
  have hw : r^p ≤ r^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr hp
  have hr0 := (le_div_iff₀ (by linarith : 0 < j-1)).mp hrj
  apply hv.trans
  apply max_le
  · apply (div_le_iff₀ hj0).mpr
    rcases hj with e|h
    · subst j
      have h3 : r ≤ 3 := by linarith
      nlinarith
    · have h2 : r ≤ 2 := by
        by_contra! hn
        nlinarith
      have h4 : r^p ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ j-1)]
  · apply (div_le_iff₀ (by linarith : 0 < m-j)).mpr
    linarith

/-- Both derivatives are negative. Multiplying a negative intercept by an
increasing denominator is precisely where a sign error would be possible. -/
theorem negative_slope {p q b r m L₁ L₂ B₁ B₂ D₁ D₂ : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hp : p = 1 + q) (hb : 0 < b)
    (hm : 4 ≤ m) (hr : 1 < r) (hL : 0 < L₂) (hL' : L₂ < L₁)
    (hd1 : 0 < D₁) (hd2 : 0 < D₂) (hB : B₂ < 0)
    (hJ : -B₂*m < 1-p*L₂)
    (hsmall : 1-p*L₁ ≤ q*(1-q)*b*L₁)
    (hint : q*(1-q)*L₂*log r ≤ L₁-L₂)
    (hint' : p*(1+b)*(L₁-L₂) ≤ B₂-B₁)
    (hpow : D₁/D₂ ≤ r^p) (hmax : D₁/D₂ ≤ 9/2) :
    B₁/D₁ < B₂/D₂ := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < L₁-L₂ := sub_pos.mpr hL'
  have hΔ : 0 < B₂-B₁ := lt_of_lt_of_le (by positivity) hint'
  let v := D₁ / D₂
  have goal : -B₂*(v-1) < B₂-B₁ := by
    by_cases hv : v ≤ 1
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr hB.le) (sub_nonpos.mpr hv)) hΔ
    have hv1 : 1 < v := not_le.mp hv
    have hvp : 0 < v-1 := sub_pos.mpr hv1
    have hvb : v - 1 ≤ 7/2 := by change v ≤ 9/2 at hmax; linarith
    have hcoef : q*(1-q) ≤ 7/40*p := by rw [hp]; exact small_coefficient q
    have hlog : v - 1 ≤ 27/8*(p*log r) := by
      have hvlog := Real.log_le_log (show 0 < v by linarith) hpow
      rw [Real.log_rpow (by linarith : 0 < r)] at hvlog
      exact (log_bound hv1.le hmax).trans (mul_le_mul_of_nonneg_left hvlog (by norm_num))
    have hq0 : 0 < 1-q := by linarith
    have ha : q*(1-q)*L₂*(v-1) ≤ 27/8*p*(L₁-L₂) := by
      calc
        _ ≤ q*(1-q)*L₂*(27/8*(p*log r)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 27/8*p*(q*(1-q)*L₂*log r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)
    have hmain : (1-p*L₂)*(v-1) ≤ 4*(B₂-B₁) := by
      calc
        _ ≤ (q*(1-q)*b*L₁ + p*(L₁-L₂))*(v-1) :=
          mul_le_mul_of_nonneg_right (by linarith) hvp.le
        _ = b*(q*(1-q)*L₂*(v-1)) + (p + q*(1-q)*b)*(L₁-L₂)*(v-1) := by ring
        _ ≤ b*(27/8*p*(L₁-L₂)) + (p + 7/40*p*b)*(L₁-L₂)*(7/2) := by
          gcongr
        _ ≤ 4*(p*(1+b)*(L₁-L₂)) := by
          nlinarith only [show 0 < p*(L₁-L₂) by positivity, show 0 < b*p*(L₁-L₂) by positivity]
        _ ≤ _ := by linarith
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 4)
    calc
      4*(-B₂*(v-1)) = -B₂*4*(v-1) := by ring
      _ ≤ -B₂*m*(v-1) := by gcongr; exact neg_nonneg.mpr hB.le
      _ < (1-p*L₂)*(v-1) := mul_lt_mul_of_pos_right hJ hvp
      _ ≤ _ := hmain
  dsimp [v] at goal
  field_simp at goal
  rw [div_lt_iff₀ hd2] at goal
  apply (div_lt_div_iff₀ hd1 hd2).mpr
  linarith

end StarProof

