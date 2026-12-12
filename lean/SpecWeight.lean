import SpecLimits
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

/-- The local weights are log p; M is the common upper bound log n. -/
def total (x : Seq) (k : ℕ) := ∑ i ∈ Finset.range k, x i

def marked (r w : Seq) (k : ℕ) := ∑ i ∈ Finset.range k, r i * w i

variable (r w : Seq) (k : ℕ)

theorem total_bound (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    0 ≤ total r k ∧ total r k ≤ (k:ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (hr i).1
  · calc
      _ ≤ ∑ _i ∈ Finset.range k, (1:ℝ) := Finset.sum_le_sum fun i _ => (hr i).2
      _ = _ := by simp

theorem upper_error (M : ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hM : ∀ i < k, w i ≤ M) :
    0 ≤ total r k * M - marked r w k ∧
    total r k * M - marked r w k ≤ (k:ℝ) * M - total w k := by
  have e : total r k * M - marked r w k =
      ∑ i ∈ Finset.range k, r i * (M - w i) := by
    unfold total marked
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [e]
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hr i).1
      (sub_nonneg.mpr (hM _ (Finset.mem_range.mp hi)))
  · calc
      _ ≤ ∑ i ∈ Finset.range k, (M - w i) := by
          apply Finset.sum_le_sum
          exact fun i hi => mul_le_of_le_one_left (sub_nonneg.mpr (hM _ (Finset.mem_range.mp hi))) (hr i).2
      _ = _ := by rw [Finset.sum_sub_distrib];simp [total]

def mean (r : Seq) (k : ℕ) := total r k / k

theorem mean_unit (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) : 0 ≤ mean r k ∧ mean r k ≤ 1 := by
  have h := total_bound r k hr
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg _),?_⟩
  by_cases hk : k = 0
  · simp [mean,hk]
  have p : 0 < (k:ℝ) := by positivity
  exact (div_le_one p).2 h.2

end DensitySpectrum

#print axioms DensitySpectrum.total_bound
#print axioms DensitySpectrum.upper_error
#print axioms DensitySpectrum.mean_unit
