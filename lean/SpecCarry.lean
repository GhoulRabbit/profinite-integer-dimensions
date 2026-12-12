import SpecEven
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

variable {r : Seq} (a : ∀ n, 0 ≤ r n ∧ r n ≤ 1)

theorem total_diff (f g : Seq) (u v : ℝ) (m : ℕ) :
    total (fun n => u * f n - v * g n) m = u * total f m - v * total g m := by
  simp [total, Finset.sum_sub_distrib,Finset.mul_sum]

include a

theorem carry_lo (c : ℝ) (b : 0 ≤ c) (d : c ≤ 1) (N m : ℕ)
    (q : ∀ n ≥ N, n < m → c ≤ r n) :
    c/2*m - (N+2:ℝ) ≤ total (picks r) m := by
  have h := early (fun n => c * parity n - 1 * thick r n) N 1
    (fun n => by
      dsimp [parity,thick]
      split <;> linarith [(a n).1]) zero_le_one m (fun n hn le => by
        dsimp [parity,thick]; split <;> linarith [q n hn le])
  rw [total_diff,one_mul,mul_one] at h
  have z := mul_le_mul_of_nonneg_left (abs_le.mp (even_error m)).1 b
  linarith [(pick_error r m).1]

theorem carry_hi (c : ℝ) (b : 0 ≤ c) (d : c ≤ 1) (N m : ℕ)
    (q : ∀ n ≥ N, n < m → r n ≤ c) :
    total (picks r) m ≤ c/2*m + (N+2:ℝ) := by
  have h := early (fun n => 1 * thick r n - c * parity n) N 1
    (fun n => by
      dsimp [parity,thick]
      split <;> linarith [(a n).2]) zero_le_one m (fun n hn le => by
        dsimp [parity,thick]; split <;> linarith [q n hn le])
  rw [total_diff,one_mul,mul_one] at h
  have z := mul_le_mul_of_nonneg_left (abs_le.mp (even_error m)).2 b
  linarith [(pick_error r m).2]

theorem carry_block (c : ℝ) (b : 0 ≤ c) (d : c ≤ 1) (N m : ℕ)
    (q : ∀ n ≥ N, n < m → r n = c) :
    |total (picks r) m - c/2*m| ≤ (N+2:ℝ) := by
  have l := carry_lo a c b d N m fun n hn h => (q n hn h).ge
  have u := carry_hi a c b d N m fun n hn h => (q n hn h).le
  rw [abs_le]; constructor <;> linarith

end DensitySpectrum

#print axioms DensitySpectrum.total_diff
#print axioms DensitySpectrum.carry_lo
#print axioms DensitySpectrum.carry_hi
#print axioms DensitySpectrum.carry_block
