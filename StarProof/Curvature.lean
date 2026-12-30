import StarProof.Roots
import StarProof.TwoValues

namespace StarProof
noncomputable section
open Real

variable {p l L b c : ℝ}

lemma delta_identity (p l t : ℝ) : delta p l t * t = slopeTerm p l t - |t-1|^(p-2) := by
  unfold delta slopeTerm phi
  ring

lemma delta_neg_arg (p l : ℝ) (hb : 0 < b) :
    delta p l (-b)*b = (1+b)^(p-2)-slopeTerm p l (-b) := by
  have he := delta_identity p l (-b)
  rw [abs_of_neg (by linarith : -b-1 < 0),show -(-b-1)=1+b by ring] at he
  linarith only [he]

theorem curvature_bound (hp : 2 < p) (hl : 1 < l) (hL : l < L)
    (hb : 0 < b) (hbc : b < c)
    (hbL : slopeTerm p l (-b)=L) (hcL : slopeTerm p l (-c)=L)
    (hpair : 0 ≤ delta p l (-b) + delta p l (-c)) :
    let db := delta p l (-b)
    let dc := delta p l (-c)
    db < 0 ∧ 0 < dc ∧ L*dc + db*((b+c)*dc+L) < 0 := by
  have hc := hb.trans hbc
  have hp1 : 1 < p := by linarith
  have hq : 1 < p-1 := by linarith
  have hs : 0 < p-2 := by linarith
  have hl0 := zero_lt_one.trans hl
  have eb := delta_neg_arg p l hb
  have ec := delta_neg_arg p l hc
  rw [hbL] at eb
  rw [hcL] at ec
  let db := delta p l (-b)
  let dc := delta p l (-c)
  let H := (1+b)^(p-2)
  let K := (1+c)^(p-2)
  have hh : H < K := Real.rpow_lt_rpow (by positivity) (by linarith) hs
  have hH : 0 < H := by unfold H; positivity
  have hK := hH.trans hh
  change db*b=H-L at eb
  change dc*c=K-L at ec
  change 0 ≤ db+dc at hpair
  have hdc : 0 < dc := by
    by_contra! h
    have hdb : 0 ≤ db := by linarith
    linarith [mul_nonneg hdb hb.le,mul_nonpos_of_nonpos_of_nonneg h hc.le]
  have hc1 : 1 < c := by
    by_contra! h
    have hk : L < K := by linarith [mul_pos hdc hc]
    have e : dc = l*c^(p-2)-K := by
      unfold dc K delta
      rw [abs_neg,abs_of_pos hc,abs_of_neg (by linarith : -c-1 < 0),
        show -(-c-1)=1+c by ring]
    have he := rpow_le_rpow hc.le h hs.le
    rw [one_rpow] at he
    linarith [mul_le_mul_of_nonneg_left he hl0.le]
  rw [below_zero hp1 (neg_neg_of_pos hb),neg_neg,sub_neg_eq_add] at hbL
  rw [below_zero hp1 (neg_neg_of_pos hc),neg_neg,sub_neg_eq_add] at hcL
  have hr := roots_bound hq hb hbc hc1 hbL.symm hcL.symm
  rw [show p-1-1=p-2 by ring] at hr
  change (b+c)*H*K < L*(c*K+b*H) at hr
  have hk : db*K + dc*H < 0 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hb hc).le
    have eb' := congrArg (fun x => x*c*K) eb
    have ec' := congrArg (fun x => x*b*H) ec
    dsimp only at eb' ec'
    linarith only [hr,eb',ec']
  have hdb : db < 0 := by
    by_contra! h
    exact not_le.mpr hk (add_nonneg (mul_nonneg h hK.le) (mul_pos hdc hH).le)
  refine ⟨hdb,hdc,?_⟩
  change L*dc+db*((b+c)*dc+L) < 0
  have eb' := congrArg (fun x => x*dc) eb
  have ec' := congrArg (fun x => x*db) ec
  dsimp only at eb' ec'
  linarith only [hk,eb',ec']

end
end StarProof
