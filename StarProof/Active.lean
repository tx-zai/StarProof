import StarProof.EnvelopeDerivative
namespace StarProof
noncomputable section
open Set Real
variable {p l d x y : ℝ}

/-- The group whose multiplicity increases with the vertex parameter at fixed branch index. -/
structure Active (p l d : ℝ) : Prop where
  hp : 1 < p
  hl : 1 < l
  regime : (2 < p ∧ d=1) ∨ (p < 2 ∧ d= -1)

lemma Active.d_ne (h : Active p l d) : d ≠ 0 := by
  rcases h.regime with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem Active.L_gt (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) :
    d < sideL p l d x := by
  have hh := mul_lt_mul_of_pos_right h.hl (rpow_pos_of_pos ha (p-1))
  have hp := h.hp
  unfold sideL
  rcases h.regime with ⟨ht,rfl⟩|⟨ht,rfl⟩
  · have h1 := add_rpow_le_rpow_add hx.le zero_le_one (show 1 ≤ p-1 by linarith)
    rw [one_rpow] at h1
    linarith
  · have h1 := rpow_add_le_add_rpow ha.le zero_le_one (sub_pos.mpr hp).le
      (show p-1 ≤ 1 by linarith)
    rw [show x+ -1+1=x by ring,one_rpow] at h1
    linarith

theorem Active.D_pos (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) :
    0 < sideD p l d x := by
  have hh := mul_lt_mul_of_pos_right h.hl (rpow_pos_of_pos ha (p-2))
  unfold sideD
  rcases h.regime with ⟨ht,rfl⟩|⟨ht,rfl⟩
  · linarith [rpow_lt_rpow hx.le (by linarith : x < x+1) (sub_pos.mpr ht)]
  · linarith [rpow_lt_rpow_of_neg ha (by linarith : x+ -1 < x) (sub_neg.mpr ht)]

lemma sideA_deriv (hp : 1 < p) (l : ℝ) (hx : 0 < x) (ha : 0 < x+d) :
    HasDerivAt (sideA p l d) (p*x*(p-1)*sideD p l d x) x := by
  have h := (sideF_deriv hp l d x).add
    (((hasDerivAt_id' x).const_mul p).mul (sideL_deriv l hx ha p))
  convert h using 1
  ring

theorem Active.A_inc (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) (hxy : x < y) :
    sideA p l d x < sideA p l d y := by
  have hd (t : ℝ) (ht : x ≤ t) :=
    sideA_deriv h.hp l (hx.trans_le ht) (show 0 < t+d by linarith)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (sideA p l d)
    (fun t => p*t*(p-1)*sideD p l d t) hxy
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  have ht0 := hx.trans ht.1
  have hh := mul_pos (mul_pos (mul_pos (zero_lt_one.trans h.hp) ht0) (sub_pos.mpr h.hp))
    (h.D_pos ht0 (by linarith [ht.1]))
  rw [he] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hh)

lemma Active.tangent_gap (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) :
    0 < -sideF p l d x-p*d*x := by
  have hp := h.hp
  let t := if d=1 then (0:ℝ) else 1
  have ht : t < x := by
    rcases h.regime with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [t] <;> linarith
  have h0 : 0 < -sideF p l d t-p*d*t := by
    rcases h.regime with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      norm_num [t,sideF,zero_rpow (show p ≠ 0 by linarith)] <;> linarith [h.hl]
  let f := fun z => -sideF p l d z - p*d*z
  have hd (z : ℝ) : HasDerivAt f (p*(sideL p l d z-d)) z := by
    have H := (sideF_deriv hp l d z).neg.sub ((hasDerivAt_id' z).const_mul (p*d))
    convert H using 1
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun z => p*(sideL p l d z-d)) ht
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hc' : 0 < c ∧ 0 < c+d := by
    have h₁ := hc.1
    rcases h.regime with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [t] at h₁ <;> constructor <;> linarith
  have hpos := mul_pos (zero_lt_one.trans hp) (sub_pos.mpr (h.L_gt hc'.1 hc'.2))
  rw [he] at hpos
  exact h0.trans (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hpos))

lemma Active.pow_gap (h : Active p l d) (hx : 0 < x) (ha : 0 < x+d) :
    0 < p*x*(x+d)*sideD p l d x-sideA p l d x := by
  have hn : x ≠ x+d := by intro he; apply h.d_ne; linarith
  have hh := tangent_high h.hp hx ha hn
  have hg := mul_lt_mul_of_pos_right h.hl (rpow_pos_of_pos ha p)
  have e (z : ℝ) (hz : 0 < z) : z^p = z^(p-2)*z*z ∧ z^(p-1)=z^(p-2)*z := by
    constructor
    · rw [← rpow_add_one hz.ne',← rpow_add_one hz.ne',show p-2+1+1=p by ring]
    rw [← rpow_add_one hz.ne',show p-2+1=p-1 by ring]
  unfold sideD sideA sideF sideL
  rw [(e x hx).1,(e x hx).2,(e _ ha).1,(e _ ha).2]
  rw [(e x hx).1,(e x hx).2,(e _ ha).1] at hh
  rw [(e _ ha).1] at hg
  linarith only [hh,hg]

end
end StarProof
