import StarProof.Graph
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace StarProof.Cubic
noncomputable section
open Finset Set
variable {m : ℕ}

def F (l t : ℝ) := |t-1|^3-l*|t|^3
def L (l t : ℝ) := l*(|t| * t)-|t-1| * (t-1)

structure Peak (l : ℝ) (y : Leaf m) : Prop where
  mn : mean y = 1
  gt : 1 < l
  eq : 1 + ∑ i, F l (y i) = 0
  bound : ∀ w : Leaf m, mean w = 1 → 1 + ∑ i, F l (w i) ≤ 0

theorem make_peak {y : Leaf m} (hm : mean y=1) (hg : 1 < score y)
    (h : ∀ w : Leaf m, score w ≤ score y) : Peak (score y) y := by
  have he (w : Leaf m) (hw : mean w=1) : 0 < energy w := by
    apply energy_pos
    rintro rfl
    norm_num [mean] at hw
  have hs (w : Leaf m) (hw : mean w=1) :
      1 + ∑ i, F (score y) (w i) = output w - score y * energy w := by
    simp [F,output,energy, hw,Finset.sum_sub_distrib,Finset.mul_sum]
    ring
  refine ⟨hm,hg,?_,?_⟩
  · rw [hs y hm,score,div_mul_cancel₀ _ (he y hm).ne',sub_self]
  · intro w hw
    rw [hs w hw]
    exact sub_nonpos.mpr ((div_le_iff₀ (he w hw)).mp (h w))

def shift (y : Leaf m) (i j : Fin m) (t : ℝ) : Leaf m :=
  fun k => if k = i then y i + t else if k = j then y j - t else y k

theorem sum_shift (y : Leaf m) {i j : Fin m} (h : i ≠ j) (t : ℝ) (g : ℝ → ℝ) :
    ∑ k, g (shift y i j t k) =
      (∑ k, g (y k)) + (g (y i+t)-g (y i)) + (g (y j-t)-g (y j)) := by
  have step (k : Fin m) : g (shift y i j t k) =
      g (y k) + (if i=k then g (y i+t)-g (y i) else 0)
        + (if j=k then g (y j-t)-g (y j) else 0) := by
    by_cases hki : k = i
    · subst k
      simp [shift,h,h.symm]
    by_cases hkj : k = j
    · subst k
      simp [shift,h,h.symm]
    simp [shift,hki,hkj,Ne.symm hki,Ne.symm hkj]
  simp [step,Finset.sum_add_distrib]

theorem mean_shift {y : Leaf m} (hy : mean y = 1) {i j : Fin m} (h : i ≠ j)
    (t : ℝ) : mean (shift y i j t)=1 := by
  rw [mean_one_iff]
  have h₀ := sum_shift y h t (fun x => x)
  have h₁ := (mean_one_iff y).mp hy
  linarith

theorem abs3 (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t|^3) (3*|x| * x) x := by
  have h := hasDerivAt_abs_rpow x (p:=(3:ℕ)) (by norm_num)
  rw [show ((3:ℕ):ℝ)-2=1 by norm_num, Real.rpow_one] at h
  simp only [Real.rpow_natCast] at h
  norm_num at h
  exact h

theorem derivF (l x : ℝ) : HasDerivAt (F l) (-3*L l x) x := by
  have hh := ((abs3 (x-1)).comp x ((hasDerivAt_id' x).sub_const (1:ℝ))).sub
    ((abs3 x).const_mul l)
  convert hh using 1
  unfold L
  ring

theorem stationary {l : ℝ} {y : Leaf m} (hy : Peak l y) (i j : Fin m) :
    L l (y i) = L l (y j) := by
  by_cases e : i=j
  · rw [e]
  let f := fun t : ℝ => F l (y i+t)+F l (y j-t)
  have hmax : IsLocalMax f 0 := by
    apply IsMaxOn.isLocalMax (s:=Set.univ) _ Filter.univ_mem
    intro t _
    have h := hy.bound _ (mean_shift hy.mn e t)
    rw [sum_shift y e t (F l)] at h
    dsimp [f]
    simp only [add_zero,sub_zero]
    linarith [hy.eq]
  have d1 : HasDerivAt (fun t => F l (y i+t)) (-3*L l (y i)) 0 := by
    simpa [Function.comp_def] using
      (derivF l (y i+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (y i))
  have d2 : HasDerivAt (fun t => F l (y j-t)) (-3*L l (y j)*(-1)) 0 := by
    simpa [Function.comp_def] using
      (derivF l (y j-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (y j))
  have hz := hmax.hasDerivAt_eq_zero (d1.add d2)
  linarith

lemma large_positive {y : Leaf m} (hy : mean y=1) : ∃ i, 1 < y i := by
  by_contra! h
  have H := Finset.sum_le_sum (s:=univ) (f:=y) (g:=fun _ => (1:ℝ)) (fun i _ => h i)
  rw [(mean_one_iff y).mp hy] at H
  norm_num at H

lemma Lpos {x : ℝ} (hx : 1 ≤ x) (l : ℝ) : L l x = (l-1)*x^2+2*x-1 := by
  rw [L,abs_of_nonneg (by linarith : 0 ≤ x),abs_of_nonneg (by linarith : 0 ≤ x-1)]
  ring

lemma Lneg {x : ℝ} (hx : x ≤ 0) (l : ℝ) : L l x = (1-l)*x^2-2*x+1 := by
  rw [L,abs_of_nonpos hx,abs_of_nonpos (by linarith : x-1 ≤ 0)]
  ring

lemma leaf_alt {l : ℝ} {y : Leaf m} (hy : Peak l y)
    {i : Fin m} (hi : 1 < y i) (j : Fin m) : y j < 0 ∨ y j = y i := by
  have h := stationary hy i j
  rw [Lpos hi.le] at h
  have hl := hy.gt
  have hli : l < L l (y j) := by
    rw [← h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ y i ^ 2 - 1 by nlinarith)]
  by_cases hj : y j < 0
  · exact Or.inl hj
  right
  have hj0 := le_of_not_gt hj
  by_cases h1 : y j ≤ 1
  · rw [L,abs_of_nonneg hj0,abs_of_nonpos (sub_nonpos.mpr h1)] at hli
    nlinarith [mul_le_mul_of_nonneg_left (show y j*y j ≤ y j by nlinarith)
        (show 0 ≤ l by linarith), mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr h1)]
  rw [Lpos (le_of_not_ge h1)] at h
  have he : (y i-y j)*((l-1)*(y i+y j)+2)=0 := by linarith
  have hp : 0 < (l-1)*(y i+y j)+2 := by
    have h₀ : 0 < l-1 := by linarith
    have h₂ : 0 < y i+y j := by linarith
    positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')).symm

/-- A cubic-specific shortcut: if two negative values were different,
their joint objective at fixed sum would be constant up to the first zero.
The new maximizer would have a forbidden zero coordinate. -/
theorem negative_unique {l : ℝ} {y : Leaf m} (hy : Peak l y) {i j : Fin m}
    (hi : y i < 0) (hj : y j < 0) : y i = y j := by
  by_contra hne
  have hij : i ≠ j := fun e => hne (e ▸ rfl)
  have hs := stationary hy i j
  rw [Lneg hi.le,Lneg hj.le] at hs
  have hp : (y i-y j)*((1-l)*(y i+y j)-2)=0 := by linarith
  have flat := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  have idn (a : ℝ) (ha : a ≤ 0) : F l a = (1-a)^3+l*a^3 := by
    rw [F,abs_of_nonpos (by linarith : a-1 ≤ 0),abs_of_nonpos ha]
    ring
  have hF : F l (y i + -y i) + F l (y j - -y i) = F l (y i) + F l (y j) := by
    rw [idn _ (by linarith : y i + -y i ≤ 0), idn _ (by linarith : y j - -y i ≤ 0),
        idn _ hi.le, idn _ hj.le]
    linarith only [congrArg (fun t : ℝ => (3*y i*y j)*t) flat]
  have hz : Peak l (shift y i j (-y i)) := by
    refine ⟨mean_shift hy.mn hij _,hy.gt,?_,hy.bound⟩
    rw [sum_shift y hij _ (F l)]
    linarith [hy.eq]
  obtain ⟨k,hk⟩ := large_positive hz.mn
  have hh := leaf_alt hz hk i
  have hzero : shift y i j (-y i) i = 0 := by simp [shift]
  rcases hh with hh|hh <;> linarith
end
end StarProof.Cubic
