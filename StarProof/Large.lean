import StarProof.Cubic
namespace StarProof.Cubic
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

/-- Positivity of the three certificate polynomials after the substitution `n = 20 + t²`. -/
theorem large_cert {t : ℝ} (ht : 0 ≤ t) :
    Check (20+t^2) 1 2 (t+5) := by
  unfold Check
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold A num den
    ring_nf
    positivity
  · unfold D num den
    ring_nf
    positivity
  · unfold disc A B C D num den
    ring_nf
    positivity

theorem large_domination {n b : ℝ} (hn : 20 ≤ n) (hb : 0 ≤ b) :
    R n 1 b < R n 2 (Real.sqrt (n-20)+5) := by
  have h := large_cert (Real.sqrt_nonneg (n-20))
  rw [Real.sq_sqrt (by linarith : 0 ≤ n-20),show 20+(n-20) = n by ring] at h
  exact check_sound (by linarith) (by norm_num) (by norm_num) hb (by positivity) h

end StarProof.Cubic
