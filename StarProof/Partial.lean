import StarProof.ArgLimit
namespace StarProof
noncomputable section
open Real Set

def changeNum (p l z w du dv : ℝ) :=
  du*sideF p l 1 z + dv*sideF p l (-1) w + (du*z-dv*w)*p*sideL p l 1 z
def fractionD (p u v z w du dv : ℝ) :=
  changeNum p (amount p u v z w) z w du dv / capacity p u v z w
def du (p : ℝ) : ℝ := if p < 2 then 0 else 1
def dv (p : ℝ) : ℝ := if p < 2 then 1 else 0
def fixedW (p : ℝ) (k : ℕ) (n w : ℝ) :=
  amount p (U p k n) (V p k n) (zAt (U p k n) (V p k n) w) w
def partialW (p : ℝ) (k : ℕ) (n w : ℝ) :=
  fractionD p (U p k n) (V p k n) (zAt (U p k n) (V p k n) w) w (du p) (dv p)

variable {u v f : ℝ → ℝ} {p n w a b : ℝ} {k : ℕ}

lemma U_deriv (p : ℝ) (k : ℕ) (n : ℝ) : HasDerivAt (U p k) (du p) n := by
  unfold U
  by_cases ht : p < 2
  · simpa [U,du,ht] using hasDerivAt_const n (k:ℝ)
  simpa [U,du,ht] using (((hasDerivAt_id' n).sub_const 1).sub_const (k:ℝ))

lemma V_deriv (p : ℝ) (k : ℕ) (n : ℝ) : HasDerivAt (V p k) (dv p) n := by
  unfold V
  by_cases ht : p < 2
  · simpa [V,dv,ht] using (((hasDerivAt_id' n).sub_const 1).sub_const (k:ℝ))
  simpa [V,dv,ht] using hasDerivAt_const n (k:ℝ)

lemma level_weight_deriv (hp : 1 < p) (l w : ℝ) (hu : 0 < u n)
    (hu' : HasDerivAt u a n) (hv' : HasDerivAt v b n) :
    HasDerivAt (fun t => level p l (u t) (v t) (zAt (u t) (v t) w) w)
      (changeNum p l (zAt (u n) (v n) w) w a b) n := by
  have hz : HasDerivAt (fun t => zAt (u t) (v t) w)
      ((b*w-a*zAt (u n) (v n) w)/(u n)) n := by
    have h := ((hv'.mul_const w).const_add 1).div hu' hu.ne'
    convert h using 1
    unfold zAt
    field_simp
    ring
  have hd := (sideF_deriv hp l 1 (zAt (u n) (v n) w)).comp n hz
  have hh := ((hu'.mul hd).const_add 1).add (hv'.mul_const (sideF p l (-1) w))
  convert hh using 1
  unfold changeNum
  field_simp
  ring

theorem amount_weight_deriv (hp : 1 < p) (_hw : 1 < w)
    (h : Pair (n-1) (u n) (v n) (zAt (u n) (v n) w) w)
    (hu' : HasDerivAt u a n) (hv' : HasDerivAt v b n) :
    HasDerivAt (fun t => amount p (u t) (v t) (zAt (u t) (v t) w) w)
      (fractionD p (u n) (v n) (zAt (u n) (v n) w) w a b) n := by
  let l := amount p (u n) (v n) (zAt (u n) (v n) w) w
  let D := fun t => capacity p (u t) (v t) (zAt (u t) (v t) w) w
  have hn : D n ≠ 0 := (h.cap_pos p).ne'
  have hd : DifferentiableAt ℝ D n := by
    have hz := ((hv'.mul_const w).const_add 1).div hu' h.hu.ne'
    exact (hu'.differentiableAt.mul
      ((hz.differentiableAt.add_const 1).rpow_const (Or.inr hp.le))).add
      (hv'.differentiableAt.mul_const ((w-1)^p))
  have hlev := level_weight_deriv hp l w h.hu hu' hv'
  have hquot := (hlev.div hd.hasDerivAt hn).add_const l
  have hzero : level p l (u n) (v n) (zAt (u n) (v n) w) w = 0 :=
    (h.zero_iff p l).mpr rfl
  rw [hzero,zero_mul,sub_zero,show ∀ r : ℝ, r*D n/(D n)^2=r/D n by
    intro r; field_simp; ring] at hquot
  apply hquot.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (eventually_ne_nhds hn)] with t ht
  change amount p (u t) (v t) (zAt (u t) (v t) w) w =
    level p l (u t) (v t) (zAt (u t) (v t) w) w / D t + l
  rw [level_expand,amount]
  unfold D at ht ⊢
  field_simp

theorem fixedW_deriv (hp : 1 < p) (hf : Feasible n k) (hw : 1 < w) :
    HasDerivAt (fun t => fixedW p k t w) (partialW p k n w) n := by
  obtain ⟨hu,hv⟩ := weights p hf.1 hf.2.le
  exact amount_weight_deriv hp hw (pair_at hf.m_gt hu hv (weights_add p n k) hw)
    (U_deriv p k n) (V_deriv p k n)

end
end StarProof
