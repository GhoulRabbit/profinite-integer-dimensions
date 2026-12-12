import SpecWeight
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

theorem mean_cancel {k : ℕ} (hk : 0 < k) (r : Seq) (M ψ : ℝ) :
    mean r k * (k*M/ψ) = total r k * M / ψ := by
  have e : (k:ℝ) ≠ 0 := by positivity
  unfold mean
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ e]

/-- The prime power and weight errors are independent of the subgroup. -/
theorem rank_estimate (r w : Seq) (k : ℕ) (M ψ H : ℝ)
    (hk : 0 < k) (hp : 0 < ψ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hm : ∀ i < k, w i ≤ M) (lo : marked r w k ≤ H)
    (hi : H - marked r w k ≤ ψ - total w k) :
    |H/ψ - mean r k| ≤ (1 - total w k / ψ) + (k*M/ψ - total w k/ψ) +
      |k*M/ψ - 1| := by
  obtain ⟨a,b⟩ := upper_error r w k M hr hm
  have e : H/ψ - mean r k = (H - total r k * M)/ψ +
      mean r k * (k*M/ψ - 1) := by
    rw [mul_sub, mean_cancel hk, mul_one, sub_div]
    ring
  have e₁ : |(H - total r k * M)/ψ| ≤ (1-total w k/ψ) +
      (k*M/ψ-total w k/ψ) := by
    rw [abs_div, abs_of_pos hp]
    have v : |H - total r k * M| ≤ (ψ-total w k) + (k*M-total w k) := by
      rw [abs_le]
      constructor <;> linarith
    have y := (div_le_div_of_nonneg_right v hp.le)
    rwa [add_div,sub_div,sub_div,div_self hp.ne'] at y
  have e₂ : |mean r k * (k*M/ψ - 1)| ≤ |k*M/ψ - 1| := by
    obtain ⟨l,u⟩ := mean_unit r k hr
    rw [abs_mul,abs_of_nonneg l]
    exact mul_le_of_le_one_left (abs_nonneg _) u
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add e₁ e₂)

end DensitySpectrum

#print axioms DensitySpectrum.mean_cancel
#print axioms DensitySpectrum.rank_estimate
