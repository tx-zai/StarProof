import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases

/-! Polynomial comparison for the cubic exponent. For a star with `n` vertices and `k`
negative leaves, normalization fixes the mean at one. Both terms of the quotient
are scaled by the square of the positive multiplicity `n - 1 - k`. -/
namespace StarProof.Cubic
noncomputable section
open Set

def num (n k b : ℝ) :=
  (n-1-k)^2 + (k+1+k*b)^3 + k*(n-1-k)^2*(1+b)^3

def den (n k b : ℝ) :=
  (n+k*b)^3 + k*(n-1-k)^2*b^3

def R (n k b : ℝ) := num n k b / den n k b

theorem den_pos {n k b : ℝ} (hn : 0 < n) (hk : 0 < k) (hb : 0 ≤ b) :
    0 < den n k b := by unfold den; positivity

/-- Expression for the normalized quotient with `n - 1 - k` leaves of value `a` and `k` of value `-b`. -/
theorem quotient {n k a b : ℝ} (hu : 0 < n-1-k) (h : (n-1-k)*a=n+k*b) :
    (1+(n-1-k)*(a-1)^3+k*(1+b)^3)/((n-1-k)*a^3+k*b^3) = R n k b := by
  have h' : k+1+k*b = (n-1-k)*(a-1) := by linarith
  unfold R num den
  rw [← h, h']
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hu.ne')]
  congr 1 <;> ring

def disc (A B C D : ℝ) :=
  27*A^2*D^2 + 4*A*C^3+4*B^3*D-B^2*C^2-18*A*B*C*D

/-- A cubic with positive leading and constant coefficients and negative discriminant
is positive on the nonnegative half-line. The function `disc` denotes the negated discriminant. -/
theorem strictCubic {A B C D : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hdisc : 0 < disc A B C D) {x : ℝ} (hx : 0 ≤ x) :
    0 < A*x^3+B*x^2+C*x+D := by
  let P : ℝ → ℝ := fun t => A*t^3+B*t^2+C*t+D
  by_contra! he
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hx hc.continuousOn
    (show (0:ℝ) ∈ Icc (P x) (P 0) from ⟨he, by simpa [P] using hd.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; simp [P,hd.ne'] at hz)
  let T := A*t^2+B*t+C
  have hT : D = -t*T := by dsimp [T]; dsimp [P] at hz; linarith
  have htneg : T < 0 := by
    by_contra! ht'
    have := mul_nonneg ht0.le ht'
    nlinarith
  have hid : disc A B C D =
      -((B+A*t)^2 - 4*A*T)*(3*A*t^2+2*B*t+C)^2 := by
    rw [hT]
    unfold disc T
    ring
  have hh : 0 ≤ (B+A*t)^2 - 4*A*T := by nlinarith [sq_nonneg (B+A*t)]
  exact (not_le.mpr hdisc) (hid ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (sq_nonneg _))

/-- Coefficients of the polynomial `den n k b * P - num n k b * Q` in `b`. -/
def A (n k P Q : ℝ) := (k^3 + k*(n-1-k)^2)*(P-Q)
def B (n k P Q : ℝ) := 3*n*k^2*P-(3*(k+1)*k^2+3*k*(n-1-k)^2)*Q
def C (n k P Q : ℝ) := 3*n^2*k*P-(3*(k+1)^2*k+3*k*(n-1-k)^2)*Q
def D (n k P Q : ℝ) := n^3*P-((k+1)^3+(1+k)*(n-1-k)^2)*Q

def Check (n k j c : ℝ) : Prop :=
  let P := num n j c
  let Q := den n j c
  0 < A n k P Q ∧ 0 < D n k P Q ∧
  0 < disc (A n k P Q) (B n k P Q) (C n k P Q) (D n k P Q)

theorem check_sound {n k j c b : ℝ} (hn : 0 < n) (hk : 0 < k) (hj : 0 < j)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : Check n k j c) :
    R n k b < R n j c := by
  obtain ⟨ha,hd,hdc⟩ := h
  apply (div_lt_div_iff₀ (den_pos hn hk hb) (den_pos hn hj hc)).mpr
  have hs := strictCubic ha hd hdc hb
  unfold A B C D at hs
  unfold num den at *
  linarith only [hs]

end
end StarProof.Cubic
