import SpecPad
import SpecEdge
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace DensitySpectrum

def parity (n : ℕ) : ℝ := if n%2=0 then 1 else 0

theorem even_count (m : ℕ) :
    2 * total parity m = (m:ℝ) + (m%2:ℕ) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total_next,mul_add,ih]
    rcases (show m%2=0 ∨ m%2=1 by omega) with a | a
    · rw [show (m+1)%2=1 by omega]
      simp [parity,a]; ring
    · rw [show (m+1)%2=0 by omega]
      simp [parity,a]

theorem even_error (m : ℕ) :
    |total parity m - (1/2:ℝ)*m| ≤ 1 := by
  have v : ((m%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show m%2 ≤ 1 by omega)
  have p : 0 ≤ ((m%2:ℕ):ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith [even_count m]

theorem even_mass (d : ℕ) : Tendsto (layer parity d) atTop (𝓝 (1/2)) := by
  have v : Tendsto (fun n => layer parity d n - 1/2) atTop (𝓝 0) := by
    apply vanishing (edge_zero d)
    filter_upwards [eventually_gt_atTop d] with n hn
    simpa using charge parity (1/2) 1 n (fun m _ => even_error m) d hn
  simpa using v.add_const (1/2:ℝ)

/-- Extending a bounded segment by a uniformly controlled tail. -/
theorem early (g : Seq) (N : ℕ) (C : ℝ) (s : ∀ n, g n ≤ C)
    (hC : 0 ≤ C) (m : ℕ) (H : ∀ n ≥ N, n < m → g n ≤ 0) : total g m ≤ N*C := by
  induction m with
  | zero => simp only [total,Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    by_cases h : n < N
    · calc
        total g (n+1) ≤ ∑ _i ∈ Finset.range (n+1), C := Finset.sum_le_sum fun i _ => s i
        _ = ((n+1:ℕ):ℝ)*C := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ N from h)) hC
    · rw [total_next]
      exact (add_le_of_nonpos_right (H _ (le_of_not_gt h) (Nat.lt_succ_self n))).trans (ih fun i hi e => H i hi (by omega))

end DensitySpectrum

#print axioms DensitySpectrum.even_count
#print axioms DensitySpectrum.even_error
#print axioms DensitySpectrum.even_mass
#print axioms DensitySpectrum.early
