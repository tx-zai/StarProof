import StarProof.Mode

namespace StarProof
noncomputable section
open Set

variable {p l m d e x y X Y u v : ℝ}

lemma along_ray (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (h : u*(m*x-d)=v*(m*y-e)) (h' : v*(m*Y-e) < u*(m*X-d)) (hy : y < Y) :
    ∃ t ∈ Ioo x X, u*(m*t-d)=v*(m*Y-e) := by
  let t := x+v*(Y-y)/u
  have ht : x < t := lt_add_of_pos_right _ (div_pos (mul_pos hv (sub_pos.mpr hy)) hu)
  have he : u*(m*t-d) = v*(m*Y-e) := by
    have h1 : u*(v*(Y-y)/u) = v*(Y-y) := mul_div_cancel₀ _ hu.ne'
    have h2 := congrArg (fun z => m*z) h1
    dsimp only at h2
    unfold t
    linarith only [h,h2]
  refine ⟨t,⟨ht,?_⟩,he⟩
  apply lt_of_mul_lt_mul_left _ (mul_pos hu hm).le
  linarith only [he,h']

lemma along_ray' (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (h : u*(m*x-d)=v*(m*y-e)) (h' : v*(m*Y-e) < u*(m*X-d)) (hx : X < x) :
    ∃ t ∈ Ioo Y y, u*(m*X-d)=v*(m*t-e) := by
  let t := y-u*(x-X)/v
  have ht : t < y := sub_lt_self _ (div_pos (mul_pos hu (sub_pos.mpr hx)) hv)
  have he : u*(m*X-d) = v*(m*t-e) := by
    have h1 : v*(u*(x-X)/v) = u*(x-X) := mul_div_cancel₀ _ hv.ne'
    have h2 := congrArg (fun z => m*z) h1
    dsimp only at h2
    unfold t
    linarith only [h,h2]
  refine ⟨t,⟨?_,ht⟩,he⟩
  apply lt_of_mul_lt_mul_left _ (mul_pos hv hm).le
  linarith only [he,h']

/-- A competitor to the right, of at least the same height, rules out a
nonpositive first profile slope. Exchange the two sides to use the left ray. -/
theorem ray_sign (hd : Side p l m d) (he : Side p l m e)
    (hu : 0 < u) (hv : 0 < v)
    (hx : origin m d < x) (hy : origin m e < y)
    (hX : origin m d < X) (hY : origin m e < Y)
    (h : u*(m*x-d)=v*(m*y-e)) (h' : v*(m*Y-e) < u*(m*X-d))
    (hbase : profile p l m d x + profile p l m e y = 0)
    (hmax : ∀ a b, origin m d < a → origin m e < b → u*(m*a-d)=v*(m*b-e) →
      profile p l m d a + profile p l m e b ≤ 0)
    (hs : sideT p l m d x ≤ 0 → 0 ≤ sideT p l m e y)
    (hother : 0 ≤ profile p l m d X + profile p l m e Y) :
    0 < sideT p l m d x := by
  have hm := zero_lt_one.trans hd.hm
  by_contra! ht
  have ht' := hs ht
  by_cases h1 : y < Y
  · obtain ⟨t,ht0,ht1⟩ := along_ray hu hv hm h h' h1
    have hle := hmax t Y (hx.trans ht0.1) hY ht1
    have hh := hd.dec (hx.trans ht0.1) ht0.2 (hd.down hx ht0.1 ht).le
    linarith only [hle,hh,hother]
  by_cases h2 : X < x
  · obtain ⟨t,ht0,ht1⟩ := along_ray' hu hv hm h h' h2
    have hle := hmax X t hX (hY.trans ht0.1) ht1
    have hh := he.inc hY ht0.1 (he.before (hY.trans ht0.1) ht0.2 ht').le
    linarith only [hle,hh,hother]
  rcases (le_of_not_gt h2).eq_or_lt with h2'|h2'
  · subst X
    have ht0 : Y < y := (le_of_not_gt h1).lt_of_ne (by rintro rfl; linarith only [h,h'])
    linarith only [he.inc hY ht0 ht',hother,hbase]
  have hh := hd.dec hx h2' ht
  rcases (le_of_not_gt h1).eq_or_lt with h1'|h1'
  · subst Y; linarith only [hh,hother,hbase]
  linarith only [hh,he.inc hY h1' ht',hother,hbase]

end
end StarProof
