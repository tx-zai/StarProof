import StarProof.Compact
import StarProof.Stationary

/-! The Euler equations for all exponents. Only the finite coordinate shift and
sum identities are reused from the cubic file. -/
namespace StarProof
noncomputable section
open Finset Set
variable {p l : ℝ} {m : ℕ} {y : Leaves m}

def phi (p t : ℝ) := |t|^(p-2)*t
def slopeTerm (p l t : ℝ) := l * phi p t - phi p (t-1)
def term (p l t : ℝ) := |t-1|^p - l*|t|^p

theorem phi_mul (hp : 1 < p) (x : ℝ) : phi p x * x = |x|^p := by
  by_cases h : x = 0
  · simp [phi,h,Real.zero_rpow (by linarith : p ≠ 0)]
  have hx := abs_pos.mpr h
  rw [phi,mul_assoc,← sq,← sq_abs x,← Real.rpow_two,← Real.rpow_add hx,sub_add_cancel]

theorem deriv_term (hp : 1 < p) (l x : ℝ) :
    HasDerivAt (term p l) (-p*slopeTerm p l x) x := by
  have hh := ((hasDerivAt_abs_rpow (x-1) hp).comp x ((hasDerivAt_id' x).sub_const (1:ℝ))).sub
    ((hasDerivAt_abs_rpow x hp).const_mul l)
  convert hh using 1
  unfold slopeTerm phi
  ring

theorem avg_iff (y : Leaves m) : average 0 y = 1 ↔ ∑ i, y i = (m:ℝ)+1 := by
  rw [average,zero_add,div_eq_iff (by positivity : (m:ℝ)+1 ≠ 0),one_mul]

theorem term_eq (p l : ℝ) (h : average 0 y = 1) :
    1 + ∑ i, term p l (y i) = deviation p y - l * input p y := by
  simp [term,deviation,input,h,sum_sub_distrib,mul_sum]
  ring

theorem norm_ne {w : Leaves m} (h : average 0 w = 1) : w ≠ 0 := by
  intro e
  simp [e,average] at h

theorem Optimal.eq (hy : Optimal p y) :
    1 + ∑ i, term p (ratio p y) (y i) = 0 := by
  rw [term_eq _ _ hy.norm,ratio,div_mul_cancel₀ _ (input_pos p (norm_ne hy.norm)).ne',sub_self]

theorem Optimal.bound (hy : Optimal p y) (w : Leaves m) (hw : average 0 w = 1) :
    1 + ∑ i, term p (ratio p y) (w i) ≤ 0 := by
  rw [term_eq _ _ hw]
  exact sub_nonpos.mpr ((div_le_iff₀ (input_pos p (norm_ne hw))).mp (hy.max w))

theorem Optimal.stationary (hy : Optimal p y) (hp : 1 < p) (i j : Fin m) :
    slopeTerm p (ratio p y) (y i) = slopeTerm p (ratio p y) (y j) := by
  by_cases e : i=j
  · rw [e]
  let f := fun t : ℝ => term p (ratio p y) (y i+t)+term p (ratio p y) (y j-t)
  have hmax : IsLocalMax f 0 := by
    apply IsMaxOn.isLocalMax (s:=Set.univ) _ Filter.univ_mem
    intro t _
    have hmean : average 0 (Cubic.shift y i j t) = 1 := by
      rw [avg_iff]
      have h₀ := Cubic.sum_shift y e t (fun x => x)
      have h₁ := (avg_iff y).mp hy.norm
      linarith
    have h := hy.bound _ hmean
    rw [Cubic.sum_shift y e t (term p (ratio p y))] at h
    dsimp [f]
    simp only [add_zero,sub_zero]
    linarith [hy.eq]
  have d1 : HasDerivAt (fun t => term p (ratio p y) (y i+t))
      (-p*slopeTerm p (ratio p y) (y i)) 0 := by
    simpa [Function.comp_def] using
      (deriv_term hp (ratio p y) (y i+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (y i))
  have d2 : HasDerivAt (fun t => term p (ratio p y) (y j-t))
      (-p*slopeTerm p (ratio p y) (y j)*(-1)) 0 := by
    simpa [Function.comp_def] using
      (deriv_term hp (ratio p y) (y j-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (y j))
  have hz := hmax.hasDerivAt_eq_zero (d1.add d2)
  apply mul_left_cancel₀ (show p ≠ 0 by linarith)
  linarith

theorem Optimal.euler (hy : Optimal p y) (hp : 1 < p) :
    ∃ L : ℝ, (∀ i, slopeTerm p (ratio p y) (y i) = L) ∧
      ((m:ℝ)+1)*L = 1 - ∑ i, phi p (y i - 1) := by
  obtain ⟨j,_⟩ := Cubic.large_positive ((Cubic.mean_one_iff y).mpr ((avg_iff y).mp hy.norm))
  let L := slopeTerm p (ratio p y) (y j)
  have hall : ∀ i, slopeTerm p (ratio p y) (y i) = L := fun i => hy.stationary hp i j
  refine ⟨L,hall,?_⟩
  have he (i : Fin m) : y i * L = -term p (ratio p y) (y i) - phi p (y i - 1) := by
    rw [← hall i,slopeTerm,term,← phi_mul hp (y i),← phi_mul hp (y i-1)]
    ring
  rw [← (avg_iff y).mp hy.norm,Finset.sum_mul]
  simp only [he,sum_sub_distrib,sum_neg_distrib]
  linarith [hy.eq]

end
end StarProof
