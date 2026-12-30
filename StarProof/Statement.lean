import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-! Power formulation of the star-graph inequality with arbitrary center value `c`
and coefficient `M = C^p`. -/
namespace StarProof
noncomputable section
open Set

def average {m : ℕ} (c : ℝ) (y : Fin m → ℝ) : ℝ :=
  (c + ∑ i, y i)/((m:ℝ)+1)

def Valid (p : ℝ) (n : ℕ) (M : ℝ) : Prop :=
  ∀ (c : ℝ) (y : Fin (n-1) → ℝ),
    |c - average c y|^p + (∑ i, |y i - average c y|^p)
      ≤ M * ∑ i, |y i - c|^p

def Best (p : ℝ) (n : ℕ) (M : ℝ) : Prop := IsLeast {z | Valid p n z} M

def oneLeaf (p n x : ℝ) : ℝ :=
  if p < 2 then
    ((n-2+x)^p + (n-2) + x^p) / ((n-2+2*x)^p + (n-2)*(1-x)^p)
  else
    ((1+x)^p+(n-2)^(p-1)*(1+x^p)) / ((1+(n-1)*x)^p+(n-2)^(p-1)*(1-x)^p)

def Exact (p : ℝ) (n : ℕ) : Prop :=
  ∃ M, Best p n M ∧ IsGreatest (oneLeaf p n '' Ioo 0 1) M

def Cutoff (p : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (Exact p n ↔ n ≤ N)

/-- Existence of an integer cutoff for each admissible real exponent. -/
def AllExponents : Prop :=
  ∀ p : ℝ, 1 < p → p ≠ 2 → ∃ N : ℕ, 5 ≤ N ∧ Cutoff p N

end
end StarProof
